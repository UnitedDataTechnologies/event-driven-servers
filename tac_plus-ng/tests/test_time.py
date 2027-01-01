"""Time ranges: "time" declarations and the "time == <name>" condition, in UTC.

Each test builds its ranges from the current time. A range that must hold
also holds for the next hour, so a test that runs across a boundary (an
hour, a day, a month) gives the same result. Each range that holds adds
"tactest-<name>=yes" to the shell authorization, as in test_policy.
"""

import calendar
import os
import time
import unittest

from tactest import LINUX, detect
from test_policy import USER, PolicyTestCase, shell_profile

UUCP_DAYS = ("Su", "Mo", "Tu", "We", "Th", "Fr", "Sa")
CRON_DAYS = ("Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat")


def utc_now_and_soon():
    """The current UTC time and the UTC time one hour later, as struct_time."""
    now = time.time()
    return time.gmtime(now), time.gmtime(now + 3600)


def sunday_first(t):
    """The day of week of a struct_time, 0 for Sunday (tm_wday is 0 for Monday)."""
    return (t.tm_wday + 1) % 7


class TimeRanges(PolicyTestCase):
    CONFIG = None

    def holds_at(self, times):
        """Start a daemon with "time <name> { <entry> }" for each (name, entry); return the names that hold."""
        decls = "".join(f"\ttime {name} {{ {entry} }}\n" for name, entry in times)
        conditions = [(name, f"time == {name}") for name, _ in times]
        self.daemon = self.start_daemon(USER + "\ttime zone = UTC\n" + decls + shell_profile(conditions))
        return self.holds()

    def test_cron_numeric_month_is_1_to_12(self):
        """crontab(5) months are 1-12; tm_mon is 0-11, so "11" held in October and "10" in November."""
        now, soon = utc_now_and_soon()
        months = sorted({now.tm_mon, soon.tm_mon})
        numbers = ",".join(map(str, months))
        names = ",".join(calendar.month_abbr[m] for m in months)
        previous = (now.tm_mon - 2) % 12 + 1
        days = ",".join(map(str, sorted({now.tm_mday, soon.tm_mday})))
        self.assertEqual(self.holds_at([
            ("month-number", f'"* * * {numbers} *"'),
            ("month-name", f'"* * * {names} *"'),
            ("previous-month", f'"* * * {previous} *"'),
            ("day-of-month", f'"* * {days} * *"'),
        ]), ["day-of-month", "month-name", "month-number"])

    def test_cron_day_of_week_7_is_sunday_in_a_range(self):
        """crontab(5): 0 and 7 are Sunday. "1-7" became "1-0" and held on no day."""
        self.assertEqual(self.holds_at([
            ("one-to-seven", '"* * * * 1-7"'),
            ("zero-to-six", '"* * * * 0-6"'),
            ("mon-to-sun", '"* * * * Mon-Sun"'),
        ]), ["mon-to-sun", "one-to-seven", "zero-to-six"])

    def test_cron_numeric_range_wraps_around(self):
        """A numeric range whose end is below its start wraps around, as "Sat-Sun" and "Nov-Jan" do.

        "3-0" and "11-1" set no bit and held on no day.
        """
        now, soon = utc_now_and_soon()
        # day of week: a range from today to Sunday (Saturday to Monday on a Sunday) holds today and tomorrow
        dow = sunday_first(now)
        dow_start, dow_end = (dow, 0) if dow else (6, 1)
        # month: from this month to January (December to February in January) holds this and the next month
        month_start, month_end = (now.tm_mon, 1) if now.tm_mon > 1 else (12, 2)
        # hour: from this hour to the hour before it holds every hour
        hour_start, hour_end = (now.tm_hour, (now.tm_hour - 1) % 24) if now.tm_hour else (23, 22)
        days = ",".join(map(str, sorted({now.tm_mday, soon.tm_mday})))
        self.assertEqual(self.holds_at([
            ("dow-number", f'"* * * * {dow_start}-{dow_end}"'),
            ("dow-name", f'"* * * * {CRON_DAYS[dow_start]}-{CRON_DAYS[dow_end]}"'),
            ("month-number", f'"* * * {month_start}-{month_end} *"'),
            ("month-name", f'"* * * {calendar.month_abbr[month_start]}-{calendar.month_abbr[month_end]} *"'),
            ("hour-number", f'"* {hour_start}-{hour_end} * * *"'),
            ("day-of-month", f'"* * {days} * *"'),
        ]), ["day-of-month", "dow-name", "dow-number", "hour-number", "month-name", "month-number"])

    def test_cron_carriage_return_is_a_separator(self):
        """CR separates fields, as LF does. A CR after "*" or after the last field was refused."""
        now, soon = utc_now_and_soon()
        days = ",".join(map(str, sorted({sunday_first(now), sunday_first(soon)})))
        self.assertEqual(self.holds_at([
            ("crlf-at-end", r'"* * * * *\r\n"'),
            ("cr-after-number", f'"* * * * {days}\\r"'),
            ("crlf-between", r'"* *\r\n* * *"'),
        ]), ["cr-after-number", "crlf-at-end", "crlf-between"])

    def test_uucp_day_list_keeps_every_day(self):
        """Each item of "Th,Su" replaced the one before it: only the last day held."""
        now, soon = utc_now_and_soon()
        held = [UUCP_DAYS[d] for d in sorted({sunday_first(now), sunday_first(soon)})]
        other = UUCP_DAYS[(sunday_first(now) + 3) % 7]
        today_first = ",".join([*held, other])
        today_last = ",".join([other, *held])
        self.assertEqual(self.holds_at([
            ("today-first", f'"{today_first}"'),
            ("today-last", f'"{today_last}"'),
            ("other-day", f'"{other}"'),
        ]), ["today-first", "today-last"])

    def test_uucp_list_without_quotes(self):
        """Without quotes, each comma of a uucp list is a token of its own. The stricter cron parser refused it."""
        now, soon = utc_now_and_soon()
        held = [UUCP_DAYS[d] for d in sorted({sunday_first(now), sunday_first(soon)})]
        other = UUCP_DAYS[(sunday_first(now) + 3) % 7]
        self.assertEqual(self.holds_at([
            ("days", ",".join([other, *held])),
            ("other-day", f"{other},{other}"),
            ("with-times", f"{other}0000-2359,Any0000-2359"),
        ]), ["days", "with-times"])

    def test_uucp_time_range_over_two_hours(self):
        """"Any0600-0758" became "* 6 * * *", the last of its cron parts: at 07:01 it did not hold."""
        now = time.gmtime()
        # the current hour is a partial hour of the range, not its last cron part
        if now.tm_min:
            start, end = f"{now.tm_hour:02d}01", f"{(now.tm_hour + 1) % 24:02d}58"
        else:
            start, end = f"{(now.tm_hour - 1) % 24:02d}00", f"{now.tm_hour:02d}58"
        self.assertEqual(self.holds_at([
            ("range", f'"Any{start}-{end}"'),
        ]), ["range"])

    def test_user_with_two_time_entries(self):
        """Two "time" entries of a user share one time table: both hold, also after a reload."""
        names = ("always", "every-day")
        lines = "".join("\t\t\t\tif (time == %s) set tactest-%s = yes\n" % (name, name) for name in names)
        user = USER.replace("\t\tpassword pap = login\n", """\t\tpassword pap = login
		time always { "* * * * *" }
		time every-day { "Any" }
		profile { script {
			if (service == shell) {
%s				permit
			}
		} }
""" % lines)
        d = self.daemon = self.start_daemon(user + "\truleset {\n\t\trule { script { permit } }\n\t}\n")
        self.assertEqual(self.holds(), ["always", "every-day"])
        retired = d.workers()
        d.reload()
        self.assertEqual(self.holds(), ["always", "every-day"])
        # the reload retired the first worker: it exits when the test closes the first connection
        d.baseline = detect.Baseline(d, since=d.baseline)
        for pid in retired:
            d.baseline.forget(pid)


class TimeRangeFromAlias(PolicyTestCase):
    """A time range with "time" and its name from an alias: the parser keeps the tokens of the alias."""

    CONFIG = USER + '\ttime zone = UTC\n\talias t { time always }\n\tt { "* * * * *" }\n' + shell_profile([("always", "time == always")])

    def test_time_range_holds(self):
        self.assertEqual(self.holds(), ["always"])


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
class TimeRangeEndsAtTheMinute(PolicyTestCase):
    """A range holds up to the end of its last minute, not one second longer.

    eval_timespec() kept its result while valid_until (the first second of the next minute) was not below the time,
    so the range of the minute before still held in second 0. The hook sets the clock of the daemon (gettimeofday())
    to that second.
    """

    CONFIG = None

    def test_range_does_not_hold_in_the_first_second_of_the_next_minute(self):
        from test_radius_udp_queue import SpawndHook   # that module imports test_tls
        hook = SpawndHook(self)
        boundary = (int(time.time()) // 60 + 2) * 60
        before, at = time.gmtime(boundary - 60), time.gmtime(boundary)
        times = [("minute-before", f'"{before.tm_min} {before.tm_hour} * * *"'),
                 ("minute-at", f'"{at.tm_min} {at.tm_hour} * * *"')]
        decls = "".join(f"\ttime {name} {{ {entry} }}\n" for name, entry in times)
        conditions = [(name, f"time == {name}") for name, _ in times]
        self.daemon = hook.start_daemon(USER + "\ttime zone = UTC\n" + decls + shell_profile(conditions))
        clock = hook.path("realtime-at")
        self.addCleanup(lambda: os.path.exists(clock) and os.unlink(clock))

        def daemon_time(t):
            with open(clock + ".new", "w") as f:
                f.write(str(t * 1000000))
            os.replace(clock + ".new", clock)

        daemon_time(boundary - 30)
        self.assertEqual(self.holds(), ["minute-before"])
        daemon_time(boundary)     # the first second of the next minute
        self.assertEqual(self.holds(), ["minute-at"])


if __name__ == "__main__":
    unittest.main()

include $(BASE)/Makefile.inc

S = etc_init.d_ftpd
E = $(INSTALLROOT)$(LIBARCHDIR_DEST)/mavis/extra

all: $(S)

$(S): ../../spawnd/extra/etc_init.d_spawnd
	sed -e 's/spawnd/ftpd/g' -e 's/^CAPS=.*/CAPS=all/'< $^ > $@

$(E)/$(S): $(S) | $(E)
	$(INSTALL) -m 0755 $^ $@

$(E):
	@mkdir -p -m 0755 $@

install: $(E) $(E)/$(S)


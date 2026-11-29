# `make check`    type-check the whole library, including the unit tests
# `make examples` regenerate mary*.musicxml, mary*.mid, peter.musicxml, peter.mid (needs GHC and xxd)

AGDA ?= agda

.PHONY: check examples clean

check:
	$(AGDA) src/Data/Musical.lagda.md

examples: build/Main
	cd build && ./Main
	mv build/mary.musicxml build/mary-duet.musicxml build/peter.musicxml .
	xxd -r -p build/mary.hex > mary.mid
	xxd -r -p build/mary-duet.hex > mary-duet.mid
	xxd -r -p build/peter.hex > peter.mid

build/Main: app/Main.agda $(shell find src -name '*.lagda.md')
	mkdir -p build
	cd app && $(AGDA) --compile --compile-dir=../build Main.agda

clean:
	rm -rf build _build

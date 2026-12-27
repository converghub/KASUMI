.DEFAULT_GOAL := dual

.PHONY: dual vector objects objects-check live prism chamber crown crown-air apps check fluid-check verify-data cae cae-check

cae:
	$(MAKE) -C kasumi-cae app

cae-check:
	$(MAKE) -C kasumi-cae check

dual:
	$(MAKE) -C kasumi-vector dual-app

vector:
	$(MAKE) -C kasumi-vector app

objects:
	$(MAKE) -C kasumi-vector objects-app

objects-check:
	$(MAKE) -C kasumi-vector objects-check

live:
	$(MAKE) -C kasumi-live app

prism:
	$(MAKE) -C kasumi-prism app

chamber:
	$(MAKE) -C kasumi app

crown:
	$(MAKE) -C kasumi-crown app

crown-air:
	$(MAKE) -C kasumi-crown-air app

# dual-app also builds Vector.
apps: dual objects live prism chamber crown crown-air

check:
	$(MAKE) -C kasumi check
	$(MAKE) -C kasumi-prism check
	$(MAKE) -C kasumi-live check
	$(MAKE) -C kasumi-vector check
	$(MAKE) -C kasumi-vector dual-check
	$(MAKE) -C kasumi-vector objects-check
	$(MAKE) -C kasumi-crown check
	$(MAKE) -C kasumi-crown-air check

fluid-check:
	$(MAKE) -C kasumi fluid-check
	$(MAKE) -C kasumi-prism fluid-check
	$(MAKE) -C kasumi-live fluid-check
	$(MAKE) -C kasumi-vector fluid-check

verify-data:
	python3 -B kasumi-crown/verify.py
	$(MAKE) -C kasumi-crown-air verify

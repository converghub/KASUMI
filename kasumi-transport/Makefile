CXX = xcrun -sdk macosx clang++
FLAGS = -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror -fobjc-arc -mmacosx-version-min=14.0
LINK = -framework Metal -framework Foundation
METAL = xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0 -Wall -Wextra -fno-fast-math
.PHONY: all
all: build/transport build/transport.metallib
build:
	mkdir -p build
build/transport.air: transport.metal Transport.h Contact.metalh Water.metalh Exchange.metalh Projection.metalh Measure.metalh | build
	$(METAL) -c $< -o $@
build/transport.metallib: build/transport.air
	xcrun -sdk macosx metallib $< -o $@
build/transport: Run.mm Clock.hpp Advance.hpp Reading.hpp Transport.h Contact.hpp Transport.hpp | build
	$(CXX) $(FLAGS) Run.mm $(LINK) -o $@

build/test-pressure: test-pressure.mm Clock.hpp Advance.hpp Reading.hpp Transport.h Contact.hpp Transport.hpp | build
	$(CXX) $(FLAGS) $< $(LINK) -o $@
build/test-clock: test-clock.cpp Clock.hpp | build
	$(CXX) -std=c++20 -Wall -Wextra -Werror -O3 $< -o $@
.PHONY: check
check: all build/test-pressure build/test-clock
	build/test-clock
	MTL_DEBUG_LAYER=1 build/test-pressure > build/pressure.csv
	@set -e; for args in '--grid 4294967296 25 200' '--n 4294967808' '--dt 0.003ms'; do \
		if build/transport $$args >build/invalid.log 2>&1; then echo "invalid argument accepted"; exit 1; fi; \
		grep -q 'Number out of range or not fully parsed' build/invalid.log || { cat build/invalid.log; exit 1; }; \
	done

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
build/transport: Run.mm Advance.hpp Reading.hpp Transport.h Contact.hpp Transport.hpp | build
	$(CXX) $(FLAGS) Run.mm $(LINK) -o $@

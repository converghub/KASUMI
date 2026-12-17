CXX=xcrun -sdk macosx clang++
OPT=-std=c++20 -O3 -ffp-contract=off -Wall -Wextra -fobjc-arc -mmacosx-version-min=14.0
LDFLAGS=-framework Metal -framework Foundation -framework QuartzCore -framework MetalKit -framework Cocoa
all: build/record build/coupled build/study build/acoustic
build:
	mkdir -p build
build/Crystal.metallib: Crystal.metal | build
	xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0 -c $< -o build/Crystal.air
	xcrun -sdk macosx metallib build/Crystal.air -o $@
build/study: Study.cpp AirFilm.hpp AirBridge.hpp Crown.hpp | build
	$(CXX) $(OPT) $< -o $@
build/record: Record.mm Scene.hpp Profile.hpp AirFilm.hpp AirBridge.hpp Crown.hpp build/Crystal.metallib | build
	$(CXX) $(OPT) $< $(LDFLAGS) -o $@

build/Crown: Crown.mm Scene.hpp Profile.hpp AirFilm.hpp AirBridge.hpp Crown.hpp build/Crystal.metallib | build
	$(CXX) $(OPT) $< $(LDFLAGS) -o $@
build/Crown.icns: build/record icon.sh
	bash icon.sh
APP = build/Kasumi-Crown-Air.app
.PHONY: app check
app: build/Crown build/Crown.icns build/Crystal.metallib Info.plist
	mkdir -p $(APP)/Contents/MacOS $(APP)/Contents/Resources
	install -m 755 build/Crown $(APP)/Contents/MacOS/Crown
	cp build/Crown.icns build/Crystal.metallib $(APP)/Contents/Resources/
	cp Info.plist $(APP)/Contents/
	plutil -lint $(APP)/Contents/Info.plist
	codesign --force --sign - $(APP)
	codesign --verify --strict $(APP)
check: app
	MTL_DEBUG_LAYER=1 $(APP)/Contents/MacOS/Crown --self-test

build/coupled: Coupled.cpp AirFilm.hpp AirBridge.hpp Crown.hpp Profile.hpp | build
	$(CXX) $(OPT) $< -o $@

build/acoustic: Acoustic.cpp AirFilm.hpp | build
	$(CXX) $(OPT) $< -o $@

.PHONY: verify reproduce
verify:
	python3 verify.py
	python3 make_view.py

reproduce: all check
	mkdir -p build/replay
	build/study build/replay >build/replay/study.log
	build/acoustic >build/replay/acoustic.csv
	build/coupled build/replay >build/replay/coupled.log
	bash timing.sh build/replay
	bash capture.sh
	cp build/capture/film.csv build/replay/
	python3 verify.py build/replay
	python3 make_view.py build/replay

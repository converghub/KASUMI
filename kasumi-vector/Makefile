CXX = xcrun -sdk macosx clang++
CPPFLAGS = -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -fobjc-arc -mmacosx-version-min=14.0
FRAMEWORKS = -framework Cocoa -framework QuartzCore -framework Metal -framework MetalKit
METAL = xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0
LIBS = build/optics.metallib build/fluid.metallib

all: build/capture build/Kasumi
TABLES = build/coarse2.f32 build/fine.f32 build/fine2.f32
.PHONY: tables
tables: generate_fine.py fine_check.py audit_pressure.py
	@set -e; for lut in $(TABLES); do \
		for src in $^; do \
			if ! test -s "$lut" || test "$src" -nt "$lut"; then \
				uv run generate_fine.py; exit 0; \
			fi; \
		done; \
	done
build:
	mkdir -p build
build/optics.air: solid-optics.metalh
build/fluid.air build/check-tracer.air: solid.metalh
build/%.air: %.metal | build
	$(METAL) $(if $(filter fluid,$*),-fno-fast-math,) -c $< -o $@
build/%.metallib: build/%.air
	xcrun -sdk macosx metallib $< -o $@
build/Render.o build/fluid-test: Solids.hpp SolidFlow.hpp
build/Render.o: Render.mm Render.hpp Fluid.hpp Pressure.hpp Plume.hpp | build
	$(CXX) $(CPPFLAGS) -c Render.mm -o $@
build/capture: Capture.mm Chamber.hpp SolidImport.hpp Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) Capture.mm build/Render.o $(FRAMEWORKS) -o $@
build/present: Present.mm Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) Present.mm build/Render.o $(FRAMEWORKS) -framework CoreGraphics -o $@
build/Kasumi: App.mm AppCheck.inc ObjectPanel.inc ObjectEdit.inc ObjectCheck.inc Still.hpp Chamber.hpp SolidImport.hpp Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) App.mm build/Render.o $(FRAMEWORKS) -framework ImageIO -framework UniformTypeIdentifiers -o $@
.PRECIOUS: build/%.air
build/breath.wav: score.py | build
	uv run score.py
build/Kasumi.icns: Icon.swift | build
	xcrun swift Icon.swift
	iconutil -c icns -o $@ build/Kasumi.iconset

OUT ?= ../output
APP = $(OUT)/Kasumi-Vector.app
CONTENTS = $(APP)/Contents
.PHONY: app check fluid-check release
app: $(CONTENTS)/_CodeSignature/CodeResources
$(CONTENTS)/_CodeSignature/CodeResources: build/Kasumi $(LIBS) Info.plist build/Kasumi.icns ja.lproj/Localizable.strings en.lproj/Localizable.strings
	plutil -lint Info.plist
	mkdir -p "$(CONTENTS)/MacOS" "$(CONTENTS)/Resources"
	install -m 755 build/Kasumi "$(CONTENTS)/MacOS/Kasumi"
	cp Info.plist "$(CONTENTS)"
	cp $(LIBS) build/Kasumi.icns "$(CONTENTS)/Resources/"
	cp -R ja.lproj en.lproj "$(CONTENTS)/Resources/"
	codesign --force --sign - --timestamp=none "$(APP)"
check: app
	codesign --verify --strict --deep --verbose=2 "$(APP)"
	"$(CONTENTS)/MacOS/Kasumi" --check
build/fluid-test: fluid-test.mm Fluid.hpp Pressure.hpp Plume.hpp | build
	$(CXX) $(CPPFLAGS) fluid-test.mm -framework Metal -framework Foundation -o $@
build/check-walls: check-walls.mm Chamber.hpp Render.hpp SolidImport.hpp Fluid.hpp SolidFlow.hpp Solids.hpp Pressure.hpp Plume.hpp | build
	$(CXX) $(CPPFLAGS) -Werror check-walls.mm -framework Metal -framework Foundation -o $@
build/check-plume: Plume.hpp check-plume.cpp | build
	$(CXX) -O3 -std=c++20 -Wall -Wextra -Werror check-plume.cpp -o $@
build/check-tracer.air: check-tracer.metal fluid.metal | build
	$(METAL) -fno-fast-math -c $< -o $@
build/check-tracer: check-tracer.mm build/check-tracer.metallib | build
	$(CXX) $(CPPFLAGS) check-tracer.mm -framework Metal -framework Foundation -o $@
fluid-check: tables build/fluid-test build/fluid.metallib build/check-tracer build/check-plume
	build/check-plume
	build/check-tracer build/check-tracer.metallib
	build/fluid-test build/fluid.metallib 64 120 zero
	build/fluid-test build/fluid.metallib 64 180 still
	build/fluid-test build/fluid.metallib 96 300 still
	build/fluid-test build/fluid.metallib 128 1200 move
	build/fluid-test build/fluid.metallib 96 600 off
	build/fluid-test build/fluid.metallib 128 120 zero "" 160
	build/fluid-test build/fluid.metallib 128 1350 move "" 160
	build/fluid-test build/fluid.metallib 128 120 zero "" 160 lift -0.5
	build/fluid-test build/fluid.metallib 128 1350 move "" 160 norm -0.5
	build/fluid-test build/fluid.metallib 128 1350 move "" 160 vector -0.5
	build/fluid-test build/fluid.metallib 128 1350 move "" 160 lift -0.5
	build/fluid-test build/fluid.metallib 128 600 off "" 160 lift -0.5
	build/fluid-test build/fluid.metallib 128 1350 move "" 160 dual -0.5
release: check
	ditto -c -k --keepParent --norsrc "$(APP)" "$(OUT)/Kasumi-Vector-macOS.zip"

DUAL = $(OUT)/Kasumi-Dual.app
.PHONY: dual-app dual-check dual-release
dual-app: app tables
	mkdir -p "$(DUAL)/Contents/MacOS" "$(DUAL)/Contents/Resources"
	install -m 755 build/Kasumi "$(DUAL)/Contents/MacOS/Kasumi"
	sed 's/Kasumi Vector/Kasumi Dual/g; s/local.kasumi.vector/local.kasumi.dual/' Info.plist > "$(DUAL)/Contents/Info.plist"
	plutil -lint "$(DUAL)/Contents/Info.plist"
	cp $(LIBS) $(TABLES) build/Kasumi.icns "$(DUAL)/Contents/Resources/"
	cp -R ja.lproj en.lproj "$(DUAL)/Contents/Resources/"
	codesign --force --sign - --timestamp=none "$(DUAL)"
dual-check: dual-app
	codesign --verify --strict --deep --verbose=2 "$(DUAL)"
	"$(DUAL)/Contents/MacOS/Kasumi" --check
dual-release: dual-check
	ditto -c -k --keepParent --norsrc "$(DUAL)" "$(OUT)/Kasumi-Dual-macOS.zip"

OBJECTS = $(OUT)/Kasumi-Objects.app
.PHONY: objects-app objects-check objects-release
objects-app: build/Kasumi $(LIBS) Info.plist build/Kasumi.icns ja.lproj/Localizable.strings en.lproj/Localizable.strings
	mkdir -p "$(OBJECTS)/Contents/MacOS" "$(OBJECTS)/Contents/Resources"
	install -m 755 build/Kasumi "$(OBJECTS)/Contents/MacOS/Kasumi"
	sed 's/Kasumi Vector/Kasumi Objects/g; s/local.kasumi.vector/local.kasumi.objects/' Info.plist > "$(OBJECTS)/Contents/Info.plist"
	plutil -lint "$(OBJECTS)/Contents/Info.plist"
	cp $(LIBS) build/Kasumi.icns "$(OBJECTS)/Contents/Resources/"
	cp -R ja.lproj en.lproj "$(OBJECTS)/Contents/Resources/"
	codesign --force --sign - --timestamp=none "$(OBJECTS)"
build/check-import: check-import.cpp SolidImport.hpp Solids.hpp | build
	$(CXX) $(CPPFLAGS) -Werror check-import.cpp -o $@
objects-check: objects-app build/check-import build/check-walls build/capture
	codesign --verify --strict --deep --verbose=2 "$(OBJECTS)"
	build/check-import
	"$(OBJECTS)/Contents/MacOS/Kasumi" --check-objects
	set -e; for s in zero partition sphere shelf pipe rod side ring fork bed pack; do build/check-walls $$s 128 160 240;done
	python3 -B check-objects.py
	build/check-walls partition 64 96 180
	build/check-walls sphere 64 0 180
	build/check-walls sphere 192 240 45
	build/check-walls partition 192 0 90
objects-release: objects-check
	ditto -c -k --keepParent --norsrc "$(OBJECTS)" "$(OUT)/Kasumi-Objects-macOS.zip"

.PHONY: array-benchmark
build/check-array.air: check-array.metal fluid.metal solid.metalh | build
	$(METAL) -fno-fast-math -c $< -o $@
build/check-array: check-array.mm Solids.hpp Chamber.hpp Render.hpp Pressure.hpp | build
	$(CXX) $(CPPFLAGS) -Werror check-array.mm -framework Metal -framework Foundation -o $@
array-benchmark: build/check-array build/check-array.metallib
	build/check-array

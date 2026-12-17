CXX = xcrun -sdk macosx clang++
CPPFLAGS = -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -fobjc-arc -mmacosx-version-min=14.0
FRAMEWORKS = -framework Cocoa -framework QuartzCore -framework Metal -framework MetalKit
METAL = xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0
LIBS = build/optics.metallib build/fluid.metallib

all: build/capture build/Kasumi
build:
	mkdir -p build
build/%.air: %.metal | build
	$(METAL) $(if $(filter fluid,$*),-fno-fast-math,) -c $< -o $@
build/%.metallib: build/%.air
	xcrun -sdk macosx metallib $< -o $@
build/Render.o: Render.mm Render.hpp Fluid.hpp | build
	$(CXX) $(CPPFLAGS) -c Render.mm -o $@
build/capture: Capture.mm Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) Capture.mm build/Render.o $(FRAMEWORKS) -o $@
build/present: Present.mm Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) Present.mm build/Render.o $(FRAMEWORKS) -framework CoreGraphics -o $@
build/Kasumi: App.mm AppCheck.inc Still.hpp Render.hpp build/Render.o $(LIBS)
	$(CXX) $(CPPFLAGS) App.mm build/Render.o $(FRAMEWORKS) -framework ImageIO -framework UniformTypeIdentifiers -o $@
.PRECIOUS: build/%.air
build/breath.wav: score.py | build
	uv run score.py
build/Kasumi.icns: Icon.swift | build
	xcrun swift Icon.swift
	iconutil -c icns -o $@ build/Kasumi.iconset

OUT ?= ../output
APP = $(OUT)/Kasumi-Live.app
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
build/fluid-test: fluid-test.mm Fluid.hpp | build
	$(CXX) $(CPPFLAGS) fluid-test.mm -framework Metal -framework Foundation -o $@
build/check-tracer.air: check-tracer.metal fluid.metal | build
	$(METAL) -fno-fast-math -c $< -o $@
build/check-tracer: check-tracer.mm build/check-tracer.metallib | build
	$(CXX) $(CPPFLAGS) check-tracer.mm -framework Metal -framework Foundation -o $@
fluid-check: build/fluid-test build/fluid.metallib build/check-tracer
	build/check-tracer build/check-tracer.metallib
	build/fluid-test build/fluid.metallib 64 120 zero
	build/fluid-test build/fluid.metallib 64 180 still
	build/fluid-test build/fluid.metallib 96 300 still
	build/fluid-test build/fluid.metallib 128 1200 move
	build/fluid-test build/fluid.metallib 96 600 off
	build/fluid-test build/fluid.metallib 128 120 zero "" 160
	build/fluid-test build/fluid.metallib 128 1350 move "" 160
release: check
	ditto -c -k --keepParent --norsrc "$(APP)" "$(OUT)/Kasumi-Live-macOS.zip"

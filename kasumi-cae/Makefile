.DEFAULT_GOAL := all
.PHONY: all setup water moments app run check studies study-water study-shock
.PHONY: check-evidence check-records check-simplex check-shock-lean study-steady study-local study-cad study-edges study-outlet
PY = build/runtime/bin/python
ARCHIVE = ../research/records/force-write
FORMAL = ../research/proofs/formal
SIMPLEX = check_arithmetic check_domain quadcheck check_mismatch check_pairing check_outlet check_force_interval
T = ../kasumi-transport
W = build/water
APP = ../output/Kasumi-CAE.app
export PYTHONPATH := .
export PYTHONDONTWRITEBYTECODE := 1
export VECLIB_MAXIMUM_THREADS := 1
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
all: setup water moments
moments: build/grid-moments.dylib
build/grid-moments.dylib: solvers/coupled_moments.cpp
	mkdir -p build
	xcrun -sdk macosx clang++ -std=c++20 -O3 -Wall -Wextra -Werror -dynamiclib -mmacosx-version-min=14.0 $< -o $@
build/pulse-refine.dylib: solvers/pulse_refine.cpp
	mkdir -p build
	xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror -dynamiclib -mmacosx-version-min=14.0 $< -o $@
setup: build/runtime/.ready
build/runtime/.ready: requirements.txt
	@mkdir -p build
	test -x $(PY) || uv venv --python 3.12.14 build/runtime
	uv pip sync --python $(PY) requirements.txt
	uv pip check --python $(PY)
	touch $@
water: $(W)/solver $(W)/motion $(W)/transport.metallib
$(W):
	mkdir -p $@
$(W)/solver: solvers/water.mm solvers/water.hpp $(wildcard $(T)/*.hpp) $(T)/Transport.h | $(W)
	xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror -fobjc-arc -mmacosx-version-min=14.0 -I$(T) $< -framework Metal -framework Foundation -o $@
# Playback of the liquid surface. It never writes a measurement.
$(W)/motion: motion/motion.mm solvers/water.mm solvers/water.hpp $(wildcard $(T)/*.hpp) $(T)/Transport.h | $(W)
	xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror -fobjc-arc -mmacosx-version-min=14.0 -I$(T) $< -framework Metal -framework Foundation -o $@
$(W)/transport.air: $(T)/transport.metal $(T)/Transport.h $(wildcard $(T)/*.metalh) | $(W)
	xcrun -sdk macosx metal -std=metal3.1 -mmacosx-version-min=14.0 -Wall -Wextra -fno-fast-math -c $< -o $@
$(W)/transport.metallib: $(W)/transport.air
	xcrun -sdk macosx metallib $< -o $@

app: all
	mkdir -p $(APP)/Contents/MacOS
	xcrun -sdk macosx swiftc -parse-as-library -target arm64-apple-macos14 -O -warnings-as-errors -framework Cocoa -framework WebKit desktop/Main.swift -o $(APP)/Contents/MacOS/KasumiCAE
	cp desktop/Info.plist $(APP)/Contents/
	codesign --force --sign - $(APP)
	codesign --verify --strict $(APP)

run: all
	$(PY) cae.py serve --open
check: all check-records check-simplex check-evidence
	MTL_DEBUG_LAYER=1 $(PY) -W error -m unittest discover -s tests -v

check-evidence: setup
	$(PY) -W error tests/check_evidence.py
	$(PY) -W error -m tests.refinement_study --check

.PHONY: check-refinement-lean
check-refinement-lean: check-evidence
	$(PY) -W error tests/lean_criteria.py evidence/refined/verdicts.csv --out build/refine-criteria.lean

check-records: setup build/pulse-refine.dylib
	$(PY) -W error -m solvers.spatial_run --study --out build/spatial-replay
	cmp build/spatial-replay/spatial.json ../research/records/spatial_result/spatial.json
	cmp build/spatial-replay/spatial.html ../research/records/spatial_result/spatial.html
	$(PY) -W error -m solvers.material_run --study --out build/affine-replay
	cmp build/affine-replay/affine.json ../research/records/free_result/affine.json
	cmp build/affine-replay/affine.html ../research/records/free_result/affine.html
	$(PY) -W error -m solvers.pulse_refine | cmp - ../research/records/free_result/pulse_refine.json
	$(PY) -W error -m solvers.rebound_view | cmp - ../research/records/free_result/rebound.html
	$(PY) -W error -m unittest tests.test_feedback tests.test_feedback_certificate tests.test_feedback_verified tests.test_feedback_series
	$(PY) -W error -m solvers.feedback --out build/feedback-replay
	cmp build/feedback-replay/feedback.json ../research/records/free_result/feedback.json
	$(PY) -W error -m solvers.feedback_certificate < build/feedback-replay/feedback.json | cmp - ../research/records/free_result/feedback_certificate.json
	$(PY) -W error -m solvers.feedback_view --out build/feedback-replay
	cmp build/feedback-replay/feedback_verified.json ../research/records/free_result/feedback_verified.json
	$(PY) -W error -m tests.check_feedback_polynomials build/feedback-replay
	cmp build/feedback-replay/index.html ../research/records/free_result/feedback.html
	$(PY) -W error -m unittest tests.test_annulus tests.test_annulus_load tests.test_annulus_view tests.test_annulus_certificate
	$(PY) -W error -m solvers.annulus --out build/annulus-replay
	cmp build/annulus-replay/annulus.json ../research/records/free_result/annulus.json
	$(PY) -W error -m solvers.annulus_view --out build/annulus-replay
	cmp build/annulus-replay/index.html ../research/records/free_result/annulus.html
	$(PY) -W error -m solvers.annulus_certificate < build/annulus-replay/annulus.json | cmp - ../research/records/free_result/annulus_certificate.json
	$(PY) -W error -m unittest tests.test_driven tests.test_driven_certificate
	$(PY) -W error -m solvers.driven --out build/driven-replay
	cmp build/driven-replay/driven.json ../research/records/free_result/driven.json
	$(PY) -W error -m solvers.driven_view < build/driven-replay/driven.json | cmp - ../research/records/free_result/driven.html
	$(PY) -W error -m solvers.driven_certificate < build/driven-replay/driven.json | cmp - ../research/records/free_result/driven_certificate.json
	$(PY) -W error -m unittest tests.test_swell tests.test_swell_gain tests.test_swell_view
	$(PY) -W error -m solvers.swell --out build/swell-replay
	cmp build/swell-replay/swell.json ../research/records/free_result/swell.json
	$(PY) -W error -m solvers.swell_view < build/swell-replay/swell.json | cmp - ../research/records/free_result/swell.html
	$(PY) -W error -m solvers.mixed --out build/mixed-replay
	$(PY) -W error -m tests.check_mixed build/mixed-replay
	cmp build/mixed-replay/mixed.json ../research/records/free_result/mixed.json
	$(PY) -W error -m solvers.mixed_view < build/mixed-replay/mixed.json | cmp - ../research/records/free_result/mixed.html
	mkdir -p build/duo-replay
	$(PY) -W error -m tests.study_duo > build/duo-replay/duo-study.json
	cmp build/duo-replay/duo-study.json ../research/records/free_result/duo-study.json
	$(PY) -W error -m solvers.duo_view < build/duo-replay/duo-study.json | cmp - ../research/records/free_result/duo.html
	$(PY) -W error -m solvers.medium --out build/lake-replay
	$(PY) -W error -m tests.check_medium build/lake-replay
	cmp build/lake-replay/medium.json ../research/records/free_result/medium.json
	cmp build/lake-replay/medium.html ../research/records/free_result/medium.html
	$(PY) -W error -m solvers.sweep_lean --view ../research/records/free_result/sweep.html < ../research/records/free_result/sweep.json | cmp - ../research/examples/sweep_record.lean
	$(PY) -W error -m solvers.material | $(PY) -W error -m solvers.material_lean | cmp - ../research/examples/material_record.lean
	$(PY) -W error -m solvers.material_cells_lean | cmp - ../research/examples/material_measurements.lean
	$(PY) -W error ../research/records/free_result/material_view.py | cmp - ../research/records/free_result/material.html
	$(PY) -W error -m solvers.horizon_shear --rate 1 --time 1/2 --cells 16 | $(PY) -W error -m solvers.horizon_lean | cmp - ../research/examples/horizon_snapshot.lean
	$(PY) -W error ../research/records/free_result/horizon_view.py | cmp - ../research/records/free_result/horizon.html
	$(PY) -W error tests/encode_thermo.py
	$(PY) -W error tests/encode_flux.py
	$(PY) -W error tests/encode_hull.py
	$(PY) tests/encode_case.py $(ARCHIVE)/cylinder | cmp - $(FORMAL)/CaseForceCylinder.lean
	$(PY) tests/encode_case.py --drag $(ARCHIVE)/drag | cmp - $(FORMAL)/CaseForceDrag.lean
	$(PY) tests/encode_patch.py $(ARCHIVE)/drag | cmp - $(FORMAL)/CaseForcePatch.lean
	$(PY) tests/encode_cube.py $(ARCHIVE)/cube-x | cmp - $(FORMAL)/CaseForceCubeSource.lean
	$(PY) tests/encode_polish.py $(ARCHIVE)/cube-x | cmp - $(FORMAL)/CaseForcePolish.lean
	$(PY) -W error ../research/examples/check_force_write.py
	$(PY) -W error tests/check_budget.py
	$(PY) -W error tests/check_budget_cube.py

check-simplex: setup
	@set -e; test -z "$$PYTHONOPTIMIZE" || { echo 'Enable Python assertions'; exit 1; }; \
	for test in $(SIMPLEX); do echo "Running $$test"; $(PY) -W error tests/simplex/$$test.py; done

check-shock-lean: setup
	test -n "$(MATHLIB_PROJECT)"
	cd "$(MATHLIB_PROJECT)" && lake env "$(CURDIR)/$(PY)" "$(CURDIR)/tests/test_shock.py" --lean

.PHONY: check-coupled check-coupled-lean
check-coupled check-coupled-lean: setup moments
	@set -eu; out=$$(mktemp -d build/coupled.XXXXXXXX); \
	echo "Three-phase case, independent comparison and viewer in $$out"; \
	$(PY) -W error cae.py run --case examples/coupled/case.json --out "$$out/run"; \
	$(PY) -W error cae.py verify $(if $(filter check-coupled-lean,$@),--lean --benchmark) "$$out/run"; \
	$(PY) -W error tests/study_coupled.py "$$out/run" --json "$$out/comparison.json"; \
	$(PY) -W error playback.py "$$out/run" "$$out/view.html"

# These studies keep their engineering targets. Exit 1 records missed targets.
studies:
	$(MAKE) -k study-steady study-local study-edges study-cad study-outlet study-shock study-water
study-steady study-local study-edges study-cad: setup
	@out=$$(mktemp -d build/$@.XXXXXXXX) && echo "$@ results in $$out/data" && \
	$(PY) -u tests/study_steady.py $(patsubst study-%,--%,$(filter-out study-steady,$@)) "$$out/data"
study-outlet: setup
	$(PY) -W error tests/test_outlet.py --stress
	$(PY) -W error tests/test_outlet.py --study >build/outlet.csv
study-shock: all
	$(PY) tests/test_shock.py --study
study-water: all
	$(PY) tests/test_water.py --study

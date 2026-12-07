# Root Makefile — canonical verification entry points for shufflemath.
#
# `make test` runs the full canonical test suite:
#   1. production Python tests (`python3 -m unittest discover -s tests`),
#   2. the visualization test suite (`visualizations/`, via its uv env).
#
# Heavier gates are separate and documented in dev/tauceti-integration/README.md:
#   - canonical Lean build:            lake build Shufflemath
#   - targeted verification gate:      bash dev/verify_next_phase.sh
#   - operator acceptance suites:      bash dev/operator_acceptance/run.sh
#                                      bash dev/operator_acceptance_20261205/run.sh
#   - independent spectral checker:    python3 dev/tauceti-integration/check_spectrum.py
#   - Tau Ceti import probe:           lake env lean dev/tauceti-integration/import_probe.lean

.PHONY: test test-python test-visualizations

test: test-python test-visualizations

test-python:
	python3 -m unittest discover -s tests

test-visualizations:
	$(MAKE) -C visualizations test

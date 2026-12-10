VENV_BIN ?= ../../.venv/bin
PYTHON ?= $(if $(wildcard $(VENV_BIN)/python),$(VENV_BIN)/python,python3)
MANIM_SLIDES ?= $(if $(wildcard $(VENV_BIN)/manim-slides),$(VENV_BIN)/manim-slides,manim-slides)
MANIM ?= $(if $(wildcard $(VENV_BIN)/manim),$(VENV_BIN)/manim,manim)
QUALITY ?= p
SCENES = TitleSlide SlideA1 SlideB1 SlideB2 SlideB3 SlideB4 SlideB5 SlideB6 SlideC1 SlideC2 SlideD1

.PHONY: render render-low present present-fullscreen pdf check clean

render:
	$(MANIM_SLIDES) render --quality $(QUALITY) slides.py $(SCENES)

render-low:
	$(MANIM_SLIDES) render --quality l slides.py $(SCENES)

present:
	$(MANIM_SLIDES) present $(SCENES)

present-fullscreen:
	$(MANIM_SLIDES) present -F $(SCENES)

pdf:
	$(PYTHON) export_pdf.py --slides-dir slides --output presentation.pdf

check:
	$(MANIM_SLIDES) checkhealth

clean:
	rm -rf slides/ media/ presentation.pdf

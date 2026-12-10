# PHYS 530 Presentation (`manim-slides`)

Animated presentation for Carlos Silva's PHYS 530 final project using Manim Community Edition (`0.22.1`) and `manim-slides` (`5.7.1`) in the classical 3Blue1Brown dark palette, built for the Qt presenter (`manim-slides present`) at `2560x1440 @ 60 fps` alongside a curated static handout (`presentation.pdf`).

## Quick Start

### View the Static PDF Handout

[`presentation.pdf`](presentation.pdf) contains 16 curated widescreen pages extracted from rendered frames: progressive bullet builds are collapsed to settled slide states while animated/conformal slides (`SlideB1`, `SlideC1`, `SlideC2`) retain initial, intermediate, and final visual states.

To regenerate `presentation.pdf` from rendered `slides/`:

```bash
make pdf
```

### Live Qt Presenter

1. Install Python dependencies (alongside `ffmpeg` and a LaTeX distribution such as TeX Live):

   ```bash
   pip install -r requirements.txt
   ```

2. Render all 11 scenes (`2560x1440 @ 60 fps`) and launch the Qt presenter:

   ```bash
   make render
   make present
   # or full-screen:
   make present-fullscreen
   ```

Equivalent direct commands (from a configured virtual environment):

```bash
manim-slides render --quality p slides.py \
  TitleSlide SlideA1 SlideB1 SlideB2 SlideB3 SlideB4 SlideB5 SlideB6 SlideC1 SlideC2 SlideD1
manim-slides present -F \
  TitleSlide SlideA1 SlideB1 SlideB2 SlideB3 SlideB4 SlideB5 SlideB6 SlideC1 SlideC2 SlideD1
```

Default Qt presenter keys (configured in `.manim-slides.toml`):
- `Right`: Next slide / beat
- `Left`: Previous slide / beat
- `Space`: Play / Pause
- `V`: Reverse current segment
- `R`: Replay current segment
- `F`: Full screen
- `H`: Hide / show cursor
- `Q`: Quit

## Repository Structure

- [`slides.py`](slides.py): Unified Manim/manim-slides scene entrypoint exporting `TitleSlide`, `SlideA1`, `SlideB1`–`SlideB6`, `SlideC1`–`SlideC2`, and `SlideD1`.
- [`part_ab.py`](part_ab.py) & [`part_cd.py`](part_cd.py): Slide scene builders for Parts A–B and Parts C–D.
- [`theme.py`](theme.py): Shared 3Blue1Brown dark theme primitives, headers, cards, pills, and Terence Tao quotation.
- [`assets_helper.py`](assets_helper.py): SVG/PNG asset loaders for OpenAI, Gemini, Claude, and the Omega-being mascot in `assets/`.
- [`pendulum_math.py`](pendulum_math.py): Numerical damped-pendulum trajectory integrator and conformal map helpers.
- [`export_pdf.py`](export_pdf.py): Generates `presentation.pdf` from curated keyframes in rendered `slides/` videos.

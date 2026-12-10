"""Asset loaders with clean 3b1b-style vector placeholders for logos and Pi-being."""
from __future__ import annotations

from pathlib import Path
import numpy as np
import manim as m

from theme import (
    BG_COLOR,
    CARD_BG,
    EXEC_COLOR,
    EXEC_FILL,
    HUMAN_COLOR,
    MATH_TEMPLATE,
    QA_COLOR,
    TEXT_MUTED,
    TEXT_PRIMARY,
    ui_text,
)

ASSETS_DIR = Path(__file__).resolve().parent / "assets"

BRAND_SPECS = {
    "openai": {"label": "OpenAI", "color": "#74AA9C", "fill": "#0F2420"},
    "gemini": {"label": "Gemini", "color": "#6BA5F7", "fill": "#101E38"},
    "claude": {"label": "Claude", "color": "#E07A4B", "fill": "#2B1810"},
}


def _find_custom_asset(stem: str) -> Path | None:
    for ext in (".svg", ".png", ".jpg", ".jpeg"):
        candidate = ASSETS_DIR / f"{stem}{ext}"
        if candidate.exists():
            return candidate
    return None


def _load_image_or_svg(path: Path, height: float) -> m.Mobject:
    if path.suffix.lower() == ".svg":
        mob = m.SVGMobject(str(path))
    else:
        mob = m.ImageMobject(str(path))
    mob.scale_to_fit_height(height)
    return mob


def _openai_placeholder_emblem(size: float = 0.62, color: str = "#74AA9C") -> m.VGroup:
    ring = m.Circle(radius=size * 0.44, stroke_color=color, stroke_width=2.2)
    petals = m.VGroup()
    for k in range(6):
        ang = k * np.pi / 3
        hex_loop = m.RegularPolygon(n=6, radius=size * 0.22, stroke_color=color, stroke_width=1.8)
        hex_loop.shift([np.cos(ang) * size * 0.16, np.sin(ang) * size * 0.16, 0])
        hex_loop.rotate(ang)
        petals.add(hex_loop)
    core = m.RegularPolygon(n=6, radius=size * 0.14, stroke_color=color, stroke_width=1.8)
    return m.VGroup(ring, petals, core)


def _gemini_placeholder_emblem(size: float = 0.62, color: str = "#6BA5F7") -> m.VGroup:
    outer = m.Circle(radius=size * 0.44, stroke_color=color, stroke_width=1.6, stroke_opacity=0.45)
    r = size * 0.36
    c = size * 0.08
    pts = [
        [0, r, 0],
        [c, c, 0],
        [r, 0, 0],
        [c, -c, 0],
        [0, -r, 0],
        [-c, -c, 0],
        [-r, 0, 0],
        [-c, c, 0],
    ]
    star = m.Polygon(*pts, stroke_color=color, stroke_width=2.0, fill_color=color, fill_opacity=0.35)
    star.round_corners(0.03)
    return m.VGroup(outer, star)


def _claude_placeholder_emblem(size: float = 0.62, color: str = "#E07A4B") -> m.VGroup:
    outer = m.Circle(radius=size * 0.44, stroke_color=color, stroke_width=1.6, stroke_opacity=0.45)
    rays = m.VGroup()
    for k in range(10):
        ang = k * np.pi / 5 + 0.12
        length = size * (0.34 if k % 2 == 0 else 0.25)
        ray = m.Line(
            [np.cos(ang) * size * 0.06, np.sin(ang) * size * 0.06, 0],
            [np.cos(ang) * length, np.sin(ang) * length, 0],
            stroke_color=color,
            stroke_width=2.4,
        )
        rays.add(ray)
    center = m.Dot(radius=size * 0.06, color=color)
    return m.VGroup(outer, rays, center)


def brand_badge(
    brand: str,
    *,
    subtitle: str | None = None,
    icon_height: float = 0.56,
    show_label: bool = True,
    badge_width: float | None = None,
    accent_override: str | None = None,
) -> m.Group:
    """Return a Group holding a custom SVG/PNG asset if present, or a clean vector placeholder."""
    key = brand.lower()
    spec = BRAND_SPECS[key]
    color = accent_override or spec["color"]
    custom = _find_custom_asset(key)

    if custom is not None:
        icon = _load_image_or_svg(custom, icon_height)
    elif key == "openai":
        icon = _openai_placeholder_emblem(icon_height, color=color)
    elif key == "gemini":
        icon = _gemini_placeholder_emblem(icon_height, color=color)
    else:
        icon = _claude_placeholder_emblem(icon_height, color=color)

    content_parts: list[m.Mobject] = [icon]
    if show_label:
        lbl = ui_text(spec["label"], font_size=17, color=color, weight=m.BOLD)
        if subtitle:
            sub = ui_text(subtitle, font_size=13, color=TEXT_MUTED)
            txt_grp = m.VGroup(lbl, sub).arrange(m.DOWN, buff=0.04, aligned_edge=m.LEFT)
        else:
            txt_grp = lbl
        content_parts.append(txt_grp)

    inner = m.Group(*content_parts).arrange(m.RIGHT, buff=0.16)
    w = max(inner.width + 0.34, badge_width or 0.0)
    h = inner.height + 0.24
    frame = m.RoundedRectangle(
        corner_radius=0.14,
        width=w,
        height=h,
        stroke_color=color,
        stroke_width=1.8,
        fill_color=spec["fill"],
        fill_opacity=0.92,
    )
    inner.move_to(frame.get_center())
    return m.Group(frame, inner)


def omega_being(height: float = 1.65) -> m.Group:
    """Load custom assets/omega_being.(svg|png) or assets/pi_being.(svg|png), or fallback to Omega."""
    custom = _find_custom_asset("omega_being") or _find_custom_asset("pi_being")
    if custom is not None:
        mob = _load_image_or_svg(custom, height)
        return m.Group(mob)

    # Vector placeholder styled as a capital Omega-being (in honor of Chaitin's constant)
    omega_glyph = m.MathTex(r"\Omega", font_size=130, color=EXEC_COLOR, tex_template=MATH_TEMPLATE)
    omega_glyph.scale_to_fit_height(height * 0.72)

    eye_l = m.Circle(radius=0.11, stroke_color=TEXT_PRIMARY, stroke_width=1.8, fill_color=m.WHITE, fill_opacity=1.0)
    eye_r = eye_l.copy()
    pupil_l = m.Dot(radius=0.045, color=m.BLACK).shift(m.RIGHT * 0.025)
    pupil_r = m.Dot(radius=0.045, color=m.BLACK).shift(m.RIGHT * 0.025)
    eyes = m.VGroup(
        m.VGroup(eye_l, pupil_l),
        m.VGroup(eye_r, pupil_r),
    ).arrange(m.RIGHT, buff=0.06)
    eyes.next_to(omega_glyph, m.UP, buff=-0.06)

    creature = m.VGroup(omega_glyph, eyes)
    tag = ui_text("Chaitin's Omega (placeholder)", font_size=12, color=TEXT_MUTED)
    tag.next_to(creature, m.DOWN, buff=0.10)
    box = m.DashedVMobject(
        m.RoundedRectangle(
            corner_radius=0.14,
            width=max(creature.width, tag.width) + 0.32,
            height=creature.height + tag.height + 0.34,
            stroke_color=EXEC_COLOR,
            stroke_width=1.3,
        ),
        num_dashes=28,
        dashed_ratio=0.55,
    )
    inner = m.VGroup(creature, tag)
    inner.move_to(box.get_center())
    return m.Group(box, inner)


def speech_bubble(
    text: str,
    *,
    color: str = TEXT_PRIMARY,
    border_color: str = EXEC_COLOR,
    fill_color: str = CARD_BG,
    font_size: float = 18,
    tail_dir: np.ndarray = m.LEFT,
    max_width: float = 3.8,
) -> m.VGroup:
    """Create a crisp speech bubble with directional pointer."""
    lbl = ui_text(text, font_size=font_size, color=color)
    if lbl.width > max_width:
        lbl.scale_to_fit_width(max_width)
    pad_x, pad_y = 0.24, 0.16
    rect = m.RoundedRectangle(
        corner_radius=0.14,
        width=lbl.width + 2 * pad_x,
        height=lbl.height + 2 * pad_y,
        stroke_color=border_color,
        stroke_width=1.8,
        fill_color=fill_color,
        fill_opacity=0.95,
    )
    lbl.move_to(rect.get_center())

    if np.allclose(tail_dir, m.LEFT):
        tip = rect.get_left() + m.LEFT * 0.24 + m.DOWN * 0.08
        b1 = rect.get_left() + m.UP * 0.10
        b2 = rect.get_left() + m.DOWN * 0.14
    elif np.allclose(tail_dir, m.RIGHT):
        tip = rect.get_right() + m.RIGHT * 0.24 + m.DOWN * 0.08
        b1 = rect.get_right() + m.UP * 0.10
        b2 = rect.get_right() + m.DOWN * 0.14
    else:
        tip = rect.get_bottom() + m.DOWN * 0.22
        b1 = rect.get_bottom() + m.LEFT * 0.12
        b2 = rect.get_bottom() + m.RIGHT * 0.12

    tail = m.Polygon(b1, b2, tip, stroke_color=border_color, stroke_width=1.6, fill_color=fill_color, fill_opacity=0.95)
    return m.VGroup(tail, rect, lbl)


def disk_icon(color: str = EXEC_COLOR, scale: float = 1.0) -> m.VGroup:
    """Create a vector storage disk / database icon."""
    w, h = 1.0 * scale, 0.28 * scale
    layers = m.VGroup()
    for i in range(3):
        body = m.RoundedRectangle(
            corner_radius=0.08 * scale,
            width=w,
            height=h,
            stroke_color=color,
            stroke_width=1.8,
            fill_color=EXEC_FILL,
            fill_opacity=0.95,
        )
        led = m.Dot(radius=0.032 * scale, color=HUMAN_COLOR if i == 0 else color)
        led.move_to(body.get_right() + m.LEFT * 0.14 * scale)
        layers.add(m.VGroup(body, led))
    layers.arrange(m.DOWN, buff=0.06 * scale)
    return layers


def padlock_icon(*, locked: bool = True, color: str = "#FC6255", scale: float = 1.0) -> m.VGroup:
    """Create a vector padlock icon (locked or unlocked)."""
    body = m.RoundedRectangle(
        corner_radius=0.08 * scale,
        width=0.56 * scale,
        height=0.44 * scale,
        stroke_color=color,
        stroke_width=2.2,
        fill_color=BG_COLOR,
        fill_opacity=0.95,
    )
    shackle = m.Arc(
        radius=0.17 * scale,
        start_angle=0,
        angle=np.pi,
        stroke_color=color,
        stroke_width=2.4,
    )
    shackle.next_to(body, m.UP, buff=-0.02 * scale)
    if not locked:
        shackle.shift(m.UP * 0.08 * scale + m.RIGHT * 0.10 * scale)
        shackle.rotate(-0.22, about_point=shackle.get_right())
    keyhole = m.Dot(radius=0.05 * scale, color=color).move_to(body.get_center())
    return m.VGroup(shackle, body, keyhole)


def warrior_core_icon(color: str = EXEC_COLOR, scale: float = 1.0) -> m.VGroup:
    """Create a stylized LLM neural-core icon for Slide B.2."""
    outer = m.Circle(radius=0.62 * scale, stroke_color=color, stroke_width=2.4, fill_color=EXEC_FILL, fill_opacity=0.92)
    nodes = [
        m.Dot(radius=0.06 * scale, color=m.WHITE).move_to(
            [0.30 * scale * np.cos(a), 0.30 * scale * np.sin(a), 0]
        )
        for a in np.linspace(0, 2 * np.pi, 6, endpoint=False)
    ]
    edges = m.VGroup()
    for i in range(len(nodes)):
        for j in range(i + 1, len(nodes)):
            if (j - i) in (1, 2, 4, 5):
                edges.add(
                    m.Line(
                        nodes[i].get_center(),
                        nodes[j].get_center(),
                        stroke_color=color,
                        stroke_width=1.2,
                        stroke_opacity=0.7,
                    )
                )
    return m.VGroup(outer, edges, *nodes)

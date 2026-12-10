"""Slide builders for Parts C and D (conformal mapping visualizations and takeaways)."""
from __future__ import annotations

import numpy as np
import manim as m

from pendulum_math import (
    bilateral_disk_w,
    bilateral_inverse_xi,
    conformal_tanh_strip,
)
from theme import (
    CARD_BORDER,
    ERROR_COLOR,
    ERROR_FILL,
    EXEC_COLOR,
    EXEC_FILL,
    HUMAN_COLOR,
    HUMAN_FILL,
    MATH_YELLOW,
    QA_COLOR,
    TEAL_ACCENT,
    TEXT_MUTED,
    TEXT_PRIMARY,
    BaseDeckSlide,
    make_card,
    make_pill,
    math_tex,
    ui_tex,
    ui_text,
)


def _complex_to_screen(z: complex, origin: np.ndarray, scale: float) -> np.ndarray:
    return origin + scale * np.array([float(np.real(z)), float(np.imag(z)), 0.0])


def _make_plane_backdrop(
    origin: np.ndarray,
    scale: float,
    box_w: float = 7.2,
    box_h: float = 5.4,
    x_lim: float = 2.1,
    y_lim: float = 1.55,
) -> tuple[m.VMobject, m.VGroup]:
    box = make_card(box_w, box_h, border_color=CARD_BORDER, fill_color="#05080E", fill_opacity=0.96)
    box.move_to(origin)

    grid = m.VGroup()
    for xv in np.arange(-2.0, 2.01, 0.5):
        if abs(xv) <= x_lim:
            p0 = _complex_to_screen(complex(xv, -y_lim), origin, scale)
            p1 = _complex_to_screen(complex(xv, y_lim), origin, scale)
            grid.add(m.Line(p0, p1, stroke_color="#182230", stroke_width=1.0))
    for yv in np.arange(-1.5, 1.51, 0.5):
        if abs(yv) <= y_lim:
            p0 = _complex_to_screen(complex(-x_lim, yv), origin, scale)
            p1 = _complex_to_screen(complex(x_lim, yv), origin, scale)
            grid.add(m.Line(p0, p1, stroke_color="#182230", stroke_width=1.0))

    re_axis = m.Arrow(
        _complex_to_screen(complex(-x_lim, 0.0), origin, scale),
        _complex_to_screen(complex(x_lim, 0.0), origin, scale),
        color="#4B5B73",
        stroke_width=1.8,
        tip_length=0.16,
        buff=0,
    )
    im_axis = m.Arrow(
        _complex_to_screen(complex(0.0, -y_lim), origin, scale),
        _complex_to_screen(complex(0.0, y_lim), origin, scale),
        color="#4B5B73",
        stroke_width=1.8,
        tip_length=0.16,
        buff=0,
    )
    return box, m.VGroup(grid, re_axis, im_axis)


def _singularity_marker(pos: np.ndarray, label_tex: str, *, with_cut: bool = False) -> m.VGroup:
    cross = m.Cross(scale_factor=0.14, color=ERROR_COLOR, stroke_width=3.2).move_to(pos)
    ring = m.Circle(radius=0.16, stroke_color=ERROR_COLOR, stroke_width=1.8).move_to(pos)
    lbl = math_tex(label_tex, font_size=22, color=ERROR_COLOR).next_to(ring, m.UR, buff=0.04)
    parts = [ring, cross, lbl]
    if with_cut:
        t = np.linspace(0, 0.42, 24)
        sign = 1.0 if pos[1] >= -0.62 else -1.0
        pts = [pos + np.array([0.04 * np.sin(24 * s), sign * (0.18 + s), 0.0]) for s in t]
        wig = m.VMobject(stroke_color=ERROR_COLOR, stroke_width=1.5, stroke_opacity=0.75)
        wig.set_points_as_corners(pts)
        parts.append(wig)
    return m.VGroup(*parts)


def build_slide_c1(scene: BaseDeckSlide) -> None:
    """Slide C.1 (Slide 8): Warm-up visual for 1/(1+z^2), poles at +/- i, and tanh(pi z / 2)."""
    scene.intro_header(
        "C.1  WARM-UP: CONFORMAL MAPPING",
        r"For $1/(1+z^2)$, poles at $\pm i$ halt a Taylor series at radius one until a conformal grid stretch maps all real time inside the disk.",
        8,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
        use_tex_title=True,
    )

    origin = np.array([-2.55, -0.62, 0.0])
    scale = 1.65
    box, axes_grp = _make_plane_backdrop(origin, scale)

    plane_lbl = math_tex(r"z\text{-plane}", font_size=22, color=TEXT_MUTED)
    plane_lbl.move_to(box.get_corner(m.UL) + m.DR * np.array([0.75, 0.30, 0]))

    real_line = m.Line(
        _complex_to_screen(-2.05 + 0j, origin, scale),
        _complex_to_screen(2.05 + 0j, origin, scale),
        stroke_color=HUMAN_COLOR,
        stroke_width=3.2,
    )
    real_lbl = math_tex(r"\mathbb{R}", font_size=22, color=HUMAN_COLOR)
    real_lbl.next_to(real_line.get_end(), m.DOWN, buff=0.10)

    f_card = make_card(5.1, 1.52, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    f_card.move_to([3.85, 1.32, 0])
    f_eq = math_tex(
        r"f(z) = \frac{1}{1 + z^2} = \sum_{n=0}^{\infty} (-1)^n z^{2n}",
        font_size=26,
        color=TEXT_PRIMARY,
    )
    if f_eq.width > 4.75:
        f_eq.scale_to_fit_width(4.75)
    f_note = ui_tex(r"Smooth for all real $x \in \mathbb{R}$", font_size=20, color=HUMAN_COLOR)
    f_grp = m.VGroup(f_eq, f_note).arrange(m.DOWN, buff=0.14).move_to(f_card.get_center())

    scene.play(
        m.FadeIn(box, axes_grp, plane_lbl),
        m.Create(real_line),
        m.FadeIn(real_lbl),
        m.FadeIn(f_card, f_grp, shift=m.LEFT * 0.12),
        run_time=0.85,
    )
    scene.next_slide()

    pole_pos = _singularity_marker(_complex_to_screen(1j, origin, scale), "+i")
    pole_neg = _singularity_marker(_complex_to_screen(-1j, origin, scale), "-i")
    scene.play(
        m.FadeIn(pole_pos, scale=0.7),
        m.FadeIn(pole_neg, scale=0.7),
        run_time=0.65,
    )
    scene.next_slide()

    r_track = m.ValueTracker(0.06)
    taylor_disk = m.always_redraw(
        lambda: m.Circle(
            radius=r_track.get_value() * scale,
            stroke_color=EXEC_COLOR,
            stroke_width=2.6,
            fill_color=EXEC_COLOR,
            fill_opacity=0.20,
        ).move_to(origin)
    )
    scene.add(taylor_disk)
    scene.play(r_track.animate.set_value(1.0), run_time=1.35, rate_func=m.smooth)
    taylor_disk.clear_updaters()

    halt_ring_p = m.Circle(radius=0.25, stroke_color=ERROR_COLOR, stroke_width=2.6).move_to(_complex_to_screen(1j, origin, scale))
    halt_ring_n = m.Circle(radius=0.25, stroke_color=ERROR_COLOR, stroke_width=2.6).move_to(_complex_to_screen(-1j, origin, scale))
    halt_pill = make_pill("Taylor disk |z| < 1 halted at R = 1", color=ERROR_COLOR, fill_color=ERROR_FILL, font_size=14)
    halt_pill.move_to([3.85, 0.22, 0])

    scene.play(
        m.Create(halt_ring_p),
        m.Create(halt_ring_n),
        m.FadeIn(halt_pill, shift=m.UP * 0.08),
        run_time=0.55,
    )
    scene.play(m.FadeOut(halt_ring_p, halt_ring_n), run_time=0.35)
    scene.next_slide()

    strip_rect = m.Rectangle(
        width=2 * 2.05 * scale,
        height=1.0 * scale,
        stroke_width=0,
        fill_color=TEAL_ACCENT,
        fill_opacity=0.18,
    ).move_to(origin)
    strip_top = m.DashedLine(
        _complex_to_screen(-2.05 + 0.5j, origin, scale),
        _complex_to_screen(2.05 + 0.5j, origin, scale),
        stroke_color=TEAL_ACCENT,
        stroke_width=1.8,
    )
    strip_bot = m.DashedLine(
        _complex_to_screen(-2.05 - 0.5j, origin, scale),
        _complex_to_screen(2.05 - 0.5j, origin, scale),
        stroke_color=TEAL_ACCENT,
        stroke_width=1.8,
    )
    strip_lbl = math_tex(r"\lvert \operatorname{Im} z \rvert < \tfrac{1}{2}", font_size=20, color=TEAL_ACCENT)
    strip_lbl.move_to(_complex_to_screen(-1.35 + 0.34j, origin, scale))

    map_card = make_card(5.1, 2.75, border_color=TEAL_ACCENT, fill_color="#071917")
    map_card.move_to([3.85, -1.62, 0])
    map_eq1 = math_tex(
        r"w(z) = \tanh\!\left(\frac{\pi}{2} z\right)",
        font_size=28,
        color=MATH_YELLOW,
    )
    map_eq2 = math_tex(
        r"\lvert \operatorname{Im} z \rvert < \frac{1}{2} \;\xrightarrow{\;\sim\;}\; \mathbb{D} = \{\lvert w \rvert < 1\}",
        font_size=22,
        color=TEXT_PRIMARY,
    )
    if map_eq2.width > 4.7:
        map_eq2.scale_to_fit_width(4.7)
    b1 = ui_tex(r"$\mathbb{R}$ maps bijectively onto $(-1, 1)$", font_size=20, color=HUMAN_COLOR)
    b2 = ui_tex(r"Poles $\pm i$ sent off to $\infty$", font_size=20, color=ERROR_COLOR)
    map_grp = m.VGroup(map_eq1, map_eq2, b1, b2).arrange(m.DOWN, buff=0.16)
    map_grp.move_to(map_card.get_center())

    scene.play(
        m.FadeOut(taylor_disk),
        m.FadeIn(strip_rect, strip_lbl),
        m.Create(strip_top),
        m.Create(strip_bot),
        m.FadeIn(map_card, map_grp, shift=m.UP * 0.12),
        run_time=0.85,
    )
    scene.next_slide()

    alpha = m.ValueTracker(0.0)
    xs_dense = np.linspace(-2.05, 2.05, 130)
    ys_dense = np.linspace(-0.495, 0.495, 45)
    y_grid_levels = [-0.495, -0.35, -0.18, 0.18, 0.35, 0.495]
    x_grid_levels = [-1.6, -1.1, -0.75, -0.45, -0.22, 0.0, 0.22, 0.45, 0.75, 1.1, 1.6]
    sample_xs = [-1.4, -0.65, 0.0, 0.65, 1.4]

    def _blend(z_arr: np.ndarray, a: float) -> np.ndarray:
        return (1.0 - a) * z_arr + a * conformal_tanh_strip(z_arr)

    def _build_morphed_grid() -> m.VGroup:
        a = float(alpha.get_value())
        grp = m.VGroup()
        for y0 in y_grid_levels:
            zs = xs_dense + 1j * y0
            ws = _blend(zs, a)
            pts = [_complex_to_screen(w, origin, scale) for w in ws]
            is_bdry = abs(abs(y0) - 0.495) < 1e-3
            curve = m.VMobject(
                stroke_color=TEAL_ACCENT if is_bdry else EXEC_COLOR,
                stroke_width=2.3 if is_bdry else 1.2,
                stroke_opacity=0.95 if is_bdry else 0.65,
            )
            curve.set_points_as_corners(pts)
            grp.add(curve)
        for x0 in x_grid_levels:
            zs = x0 + 1j * ys_dense
            ws = _blend(zs, a)
            pts = [_complex_to_screen(w, origin, scale) for w in ws]
            curve = m.VMobject(stroke_color=EXEC_COLOR, stroke_width=1.1, stroke_opacity=0.6)
            curve.set_points_as_corners(pts)
            grp.add(curve)
        ws_re = _blend(xs_dense + 0j, a)
        re_pts = [_complex_to_screen(w, origin, scale) for w in ws_re]
        re_curve = m.VMobject(stroke_color=HUMAN_COLOR, stroke_width=3.6)
        re_curve.set_points_as_corners(re_pts)
        grp.add(re_curve)
        for sx in sample_xs:
            w_pt = _blend(np.array([complex(sx, 0.0)]), a)[0]
            grp.add(m.Dot(_complex_to_screen(w_pt, origin, scale), radius=0.065, color=MATH_YELLOW))
        return grp

    morph_grid = m.always_redraw(_build_morphed_grid)
    scene.play(
        m.FadeOut(strip_rect, strip_top, strip_bot, strip_lbl, real_line, real_lbl),
        m.FadeIn(morph_grid),
        run_time=0.45,
    )

    w_lbl = math_tex(r"w\text{-plane: }\mathbb{D}", font_size=22, color=MATH_YELLOW)
    w_lbl.move_to(plane_lbl.get_center())
    disk_circle = m.Circle(radius=scale, stroke_color=MATH_YELLOW, stroke_width=2.4, fill_color=TEAL_ACCENT, fill_opacity=0.14).move_to(origin)

    scene.play(
        alpha.animate.set_value(1.0),
        pole_pos.animate.shift(m.UP * 1.45).set_opacity(0.0),
        pole_neg.animate.shift(m.DOWN * 1.45).set_opacity(0.0),
        m.ReplacementTransform(plane_lbl, w_lbl),
        run_time=2.4,
        rate_func=m.smooth,
    )
    morph_grid.clear_updaters()
    disk_lbl = math_tex(r"\mathbb{D} = \{\lvert w \rvert < 1\}", font_size=20, color=MATH_YELLOW)
    disk_lbl.move_to(origin + m.UP * (scale + 0.28))
    re_img_lbl = math_tex(r"(-1, 1)", font_size=20, color=HUMAN_COLOR)
    re_img_lbl.move_to(origin + m.DOWN * 0.28)
    scene.play(m.Create(disk_circle), m.FadeIn(disk_lbl, re_img_lbl), run_time=0.55)


def build_slide_c2(scene: BaseDeckSlide) -> None:
    """Slide C.2 (Slide 9): Larger ODE, hedged singularities, plain-word safe strip, 1 click per morph step."""
    scene.intro_header(
        "C.2  PENDULUM BILATERAL CONFORMAL MAP",
        "Because pendulum singularities cannot be pinned down explicitly, we shade a guaranteed singularity-free channel and apply the bilateral map strictly inside it.",
        9,
        accent=EXEC_COLOR,
        fill_color=EXEC_FILL,
    )

    origin = np.array([-2.55, -0.62, 0.0])
    scale = 1.65
    box, axes_grp = _make_plane_backdrop(origin, scale)
    plane_lbl = math_tex(r"\xi\text{-plane}", font_size=22, color=TEXT_MUTED)
    plane_lbl.move_to(box.get_corner(m.UL) + m.DR * np.array([0.75, 0.30, 0]))

    real_line = m.Line(
        _complex_to_screen(-2.05 + 0j, origin, scale),
        _complex_to_screen(2.05 + 0j, origin, scale),
        stroke_color=HUMAN_COLOR,
        stroke_width=3.2,
    )

    kappa_v = 0.72
    eta_v = 0.60
    scale_l_v = 4.0 * eta_v / np.pi

    sing_specs = [
        (-1.35 + 0.92j, 0.12, 0.12),
        (-0.45 + 1.12j, -0.14, 0.10),
        (0.55 + 1.10j, 0.15, 0.10),
        (1.42 + 0.88j, -0.12, 0.12),
        (-1.20 - 0.92j, 0.13, -0.10),
        (0.25 - 1.04j, -0.15, -0.08),
        (1.30 - 0.90j, 0.12, -0.10),
    ]
    drift_t = m.ValueTracker(0.0)
    sing_markers = m.always_redraw(
        lambda: m.VGroup(
            *[
                _singularity_marker(
                    _complex_to_screen(
                        z0 + dx * np.sin(2.4 * drift_t.get_value() + idx) + 1j * dy * np.cos(1.9 * drift_t.get_value() + idx),
                        origin,
                        scale,
                    ),
                    "?",
                    with_cut=True,
                )
                for idx, (z0, dx, dy) in enumerate(sing_specs)
            ]
        )
    )

    # Click 1: Larger two-line ODE card + hedged singularity note + drifting ? singularities
    ode_card = make_card(5.1, 1.48, border_color=EXEC_COLOR, fill_color=EXEC_FILL)
    ode_card.move_to([3.85, 1.38, 0])
    ode_eq = math_tex(
        r"\vartheta'' + \gamma\vartheta' + \sin\vartheta = 0",
        font_size=31,
        color=MATH_YELLOW,
    )
    xi_eq = math_tex(
        r"\xi = \sqrt{b}(t - t_0)",
        font_size=21,
        color=TEXT_PRIMARY,
    )
    ode_sub = ui_text(
        "We could not pin down exact singularity locations (?)",
        font_size=14,
        color=ERROR_COLOR,
    )
    if ode_sub.width > 4.72:
        ode_sub.scale_to_fit_width(4.72)
    ode_grp = m.VGroup(ode_eq, xi_eq, ode_sub).arrange(m.DOWN, buff=0.09).move_to(ode_card.get_center())

    scene.play(
        m.FadeIn(box, axes_grp, plane_lbl),
        m.Create(real_line),
        m.FadeIn(ode_card, ode_grp, shift=m.LEFT * 0.1),
        run_time=0.7,
    )
    scene.add(sing_markers)
    scene.play(drift_t.animate.set_value(1.6), run_time=1.3, rate_func=m.smooth)
    scene.next_slide()

    # Click 2: Shade guaranteed singularity-free channel + accessible plain-words safe region card
    u_dense = np.linspace(-2.05, 2.05, 130)
    top_xi = bilateral_inverse_xi(u_dense + 1j * eta_v, kappa_v)
    bot_xi = bilateral_inverse_xi(u_dense - 1j * eta_v, kappa_v)
    poly_pts = (
        [_complex_to_screen(z, origin, scale) for z in top_xi]
        + [_complex_to_screen(z, origin, scale) for z in bot_xi[::-1]]
    )
    funnel_fill = m.Polygon(*poly_pts, stroke_width=0, fill_color=TEAL_ACCENT, fill_opacity=0.22)
    funnel_top = m.VMobject(stroke_color=TEAL_ACCENT, stroke_width=2.3)
    funnel_top.set_points_as_corners([_complex_to_screen(z, origin, scale) for z in top_xi])
    funnel_bot = m.VMobject(stroke_color=TEAL_ACCENT, stroke_width=2.3)
    funnel_bot.set_points_as_corners([_complex_to_screen(z, origin, scale) for z in bot_xi])

    picard_card = make_card(5.1, 1.68, border_color=TEAL_ACCENT, fill_color="#071917")
    picard_card.move_to([3.85, -0.34, 0])
    pic_h = ui_text("Guaranteed Singularity-Free Channel", font_size=16, color=TEAL_ACCENT, weight=m.BOLD)
    pic_body = ui_tex(
        r"\parbox{7.2cm}{\raggedright Complex Picard bounds guarantee a safe analytic strip along $\mathbb{R}$ that narrows exponentially away from $t_0$ (as backward speeds can grow exponentially).}",
        font_size=21,
        color=TEXT_PRIMARY,
    )
    if pic_body.width > 4.68:
        pic_body.scale_to_fit_width(4.68)
    pic_grp = m.VGroup(pic_h, pic_body).arrange(m.DOWN, buff=0.12, aligned_edge=m.LEFT)
    if pic_grp.height > 1.40:
        pic_grp.scale_to_fit_height(1.40)
    pic_grp.move_to(picard_card.get_center())

    scene.play(
        m.FadeIn(funnel_fill),
        m.Create(funnel_top),
        m.Create(funnel_bot),
        m.FadeIn(picard_card, pic_grp, shift=m.UP * 0.1),
        drift_t.animate.set_value(2.8),
        run_time=1.0,
    )
    scene.next_slide()

    # Click 3: Show Bilateral Conformal Map equation + two geometric steps
    map_card = make_card(5.1, 1.98, border_color=MATH_YELLOW, fill_color="#1A1607")
    map_card.move_to([3.85, -2.34, 0])
    bmap_eq = math_tex(
        r"\psi_{\mathbb{R}}(x) = \tanh\!\left(\frac{\sinh(\kappa x)}{L}\right), \qquad L = \frac{\kappa R_0}{\pi}",
        font_size=21,
        color=MATH_YELLOW,
    )
    if bmap_eq.width > 4.75:
        bmap_eq.scale_to_fit_width(4.75)
    step1_lbl = ui_tex(r"1.\ $\sinh(\kappa x)$: flattens funnel into a uniform strip", font_size=20, color=TEAL_ACCENT)
    step2_lbl = ui_tex(r"2.\ $\tanh(\cdot / L)$: maps uniform strip onto unit disk $\mathbb{D}$", font_size=20, color=HUMAN_COLOR)
    for mob in (step1_lbl, step2_lbl):
        if mob.width > 4.46:
            mob.scale_to_fit_width(4.46)
    bmap_grp = m.VGroup(bmap_eq, step1_lbl, step2_lbl).arrange(m.DOWN, buff=0.12).move_to(map_card.get_center())

    scene.play(
        m.FadeIn(map_card, bmap_grp, shift=m.UP * 0.12),
        drift_t.animate.set_value(3.8),
        run_time=0.9,
    )
    sing_markers.clear_updaters()
    scene.next_slide()

    # Click 4: Conformal Morph Step 1 (xi-funnel -> uniform tau-strip)
    stage = m.ValueTracker(0.0)
    v_levels = [-eta_v, -0.44, -0.22, 0.22, 0.44, eta_v]
    u_levels = [-1.75, -1.25, -0.8, -0.4, 0.0, 0.4, 0.8, 1.25, 1.75]
    vs_dense = np.linspace(-eta_v, eta_v, 42)
    sample_us = [-1.45, -0.7, 0.0, 0.7, 1.45]

    def _eval_stage(tau_arr: np.ndarray, st: float) -> np.ndarray:
        xi_arr = bilateral_inverse_xi(tau_arr, kappa_v)
        if st <= 1.0:
            return (1.0 - st) * xi_arr + st * tau_arr
        s2 = st - 1.0
        w_arr = bilateral_disk_w(tau_arr, scale_l_v)
        return (1.0 - s2) * tau_arr + s2 * w_arr

    def _build_bilateral_grid() -> m.VGroup:
        st = float(stage.get_value())
        grp = m.VGroup()
        for v0 in v_levels:
            taus = u_dense + 1j * v0
            pts_c = _eval_stage(taus, st)
            pts = [_complex_to_screen(c, origin, scale) for c in pts_c]
            is_bdry = abs(abs(v0) - eta_v) < 1e-3
            curve = m.VMobject(
                stroke_color=TEAL_ACCENT if is_bdry else EXEC_COLOR,
                stroke_width=2.4 if is_bdry else 1.2,
                stroke_opacity=0.95 if is_bdry else 0.65,
            )
            curve.set_points_as_corners(pts)
            grp.add(curve)
        for u0 in u_levels:
            taus = u0 + 1j * vs_dense
            pts_c = _eval_stage(taus, st)
            pts = [_complex_to_screen(c, origin, scale) for c in pts_c]
            curve = m.VMobject(stroke_color=EXEC_COLOR, stroke_width=1.1, stroke_opacity=0.6)
            curve.set_points_as_corners(pts)
            grp.add(curve)
        re_c = _eval_stage(u_dense + 0j, st)
        re_curve = m.VMobject(stroke_color=HUMAN_COLOR, stroke_width=3.6)
        re_curve.set_points_as_corners([_complex_to_screen(c, origin, scale) for c in re_c])
        grp.add(re_curve)
        for su in sample_us:
            pt = _eval_stage(np.array([complex(su, 0.0)]), st)[0]
            grp.add(m.Dot(_complex_to_screen(pt, origin, scale), radius=0.065, color=MATH_YELLOW))
        return grp

    bi_grid = m.always_redraw(_build_bilateral_grid)
    scene.play(
        m.FadeOut(funnel_fill, funnel_top, funnel_bot, real_line),
        m.FadeIn(bi_grid),
        run_time=0.35,
    )

    tau_lbl = math_tex(r"\tau\text{-strip: }\lvert\operatorname{Im}\tau\rvert<\eta", font_size=20, color=TEAL_ACCENT)
    tau_lbl.move_to(plane_lbl.get_center() + m.RIGHT * 0.45)
    scene.play(
        stage.animate(rate_func=m.smooth).set_value(1.0),
        sing_markers.animate(rate_func=m.smooth).set_opacity(0.0),
        m.ReplacementTransform(plane_lbl, tau_lbl, rate_func=m.smooth),
        m.Indicate(step1_lbl, color=TEAL_ACCENT, scale_factor=1.04, rate_func=m.there_and_back),
        run_time=1.65,
    )
    scene.next_slide()

    # Click 5: Conformal Morph Step 2 (uniform tau-strip -> unit disk D)
    w_lbl = math_tex(r"w\text{-plane: }\mathbb{D}", font_size=22, color=MATH_YELLOW)
    w_lbl.move_to(box.get_corner(m.UL) + m.DR * np.array([0.85, 0.30, 0]))
    disk_circle = m.Circle(radius=scale, stroke_color=MATH_YELLOW, stroke_width=2.4, fill_color=TEAL_ACCENT, fill_opacity=0.14).move_to(origin)

    scene.play(
        stage.animate(rate_func=m.smooth).set_value(2.0),
        m.ReplacementTransform(tau_lbl, w_lbl, rate_func=m.smooth),
        m.Indicate(step2_lbl, color=HUMAN_COLOR, scale_factor=1.04, rate_func=m.there_and_back),
        run_time=1.75,
    )
    bi_grid.clear_updaters()
    re_disk_lbl = math_tex(r"t\in\mathbb{R} \;\mapsto\; (-1,1) \subset \mathbb{D}", font_size=20, color=HUMAN_COLOR)
    re_disk_lbl.move_to(origin + m.DOWN * (scale + 0.32))
    scene.play(m.Create(disk_circle), m.FadeIn(re_disk_lbl), run_time=0.5)
    scene.next_slide()

    # Click 6: Qualitative punchline series card with proper LaTeX for A_n and 10^8
    final_card = make_card(5.1, 3.56, border_color=HUMAN_COLOR, fill_color=HUMAN_FILL)
    final_card.move_to([3.85, -1.48, 0])
    final_h = ui_text("Exact Global Series Representation", font_size=17, color=HUMAN_COLOR, weight=m.BOLD)
    final_eq = math_tex(
        r"\theta(t) = \sum_{n=0}^{\infty} A_n\,\psi_{\mathbb{R}}\!\bigl(\sqrt{b}(t - t_0)\bigr)^n \qquad \forall\, t \in \mathbb{R}",
        font_size=22,
        color=TEXT_PRIMARY,
    )
    if final_eq.width > 4.75:
        final_eq.scale_to_fit_width(4.75)

    p_b1 = ui_tex(r"Algebraic recurrence determines every $A_n$", font_size=22, color=TEXT_PRIMARY)
    p_b2 = ui_tex(
        r"\parbox{7.8cm}{\centering Sundman-slow convergence (e.g.\ $> 10^8$ terms): exactness and Lean verification over runtime speed}",
        font_size=21,
        color=QA_COLOR,
    )
    for mob in (p_b1, p_b2):
        if mob.width > 4.70:
            mob.scale_to_fit_width(4.70)
    final_grp = m.VGroup(final_h, final_eq, p_b1, p_b2).arrange(m.DOWN, buff=0.22)
    final_grp.move_to(final_card.get_center())

    scene.play(
        m.FadeOut(picard_card, pic_grp, map_card, bmap_grp),
        run_time=0.45,
    )
    scene.play(
        m.FadeIn(final_card, final_grp, shift=m.UP * 0.12),
        run_time=0.75,
    )


def build_slide_d1(scene: BaseDeckSlide) -> None:
    """Slide D.1 (Slide 10): Minimalist 3b1b Computer Modern serif quote + clean closing synthesis."""
    scene.intro_header(
        "D.1  TAKEAWAYS FOR PHYSICISTS",
        "Echoing Terence Tao's observation on unreadable AI proofs, verifiable agents shift a physicist's craft toward framing problems, oversight, and trust.",
        10,
        accent=HUMAN_COLOR,
        fill_color=HUMAN_FILL,
    )

    # Click 1: Minimalist 3b1b-style serif quote directly on pure black (no heavy box borders)
    quote_tex = ui_tex(
        r"\parbox{14.4cm}{\raggedright\setlength{\baselineskip}{1.35em}"
        r"``The increasing capability of AI tools in mathematics runs the risk of decoupling "
        r"the explicit and implicit goals from each other. It could soon be possible to generate "
        r"AI solutions to problems which may be technically correct, but which do not adequately "
        r"cite their influences; do not highlight the main ideas and difficulties; do not suggest "
        r"insights or future directions; and do not train their human authors to become more "
        r"skilled in the subject.''}",
        font_size=27,
        color=TEXT_PRIMARY,
    )
    if quote_tex.width > 12.2:
        quote_tex.scale_to_fit_width(12.2)

    attrib_tex = ui_tex(
        r"-Terence Tao (What's new, Nov.\ 20, 2026)",
        font_size=24,
        color=QA_COLOR,
    )
    attrib_tex.next_to(quote_tex, m.DOWN, buff=0.22).align_to(quote_tex, m.RIGHT).shift(m.LEFT * 0.35)

    quote_block = m.VGroup(quote_tex, attrib_tex).move_to([0, 1.16, 0])

    asym_line = ui_tex(
        r"\mbox{Comprehension asymmetry: $\sim 1$ week to absorb a known-valid proof vs.\ months unassisted}",
        font_size=20,
        color=TEXT_MUTED,
    )
    if asym_line.width > 12.2:
        asym_line.scale_to_fit_width(12.2)
    asym_line.move_to([0, -0.34, 0])

    scene.play(m.Write(quote_tex, run_time=1.35), run_time=1.35)
    scene.play(
        m.FadeIn(attrib_tex, shift=m.LEFT * 0.12),
        m.FadeIn(asym_line, shift=m.UP * 0.08),
        run_time=0.65,
    )
    scene.next_slide()

    # Click 2: Left bottom column - Embodied Human Anchor
    l_bar = m.Line([-6.1, -0.92, 0], [-0.35, -0.92, 0], stroke_color=HUMAN_COLOR, stroke_width=2.4)
    l_h = ui_text("Embodied Human Anchor", font_size=18, color=HUMAN_COLOR, weight=m.BOLD)
    l_items = m.VGroup(
        ui_text("Institutional library portals (GT & PSU)", font_size=15, color=TEXT_PRIMARY),
        ui_text("Diagnosing hardware limits (RAM / SHA-256)", font_size=15, color=TEXT_PRIMARY),
        ui_text("Pooling compute credits & scientific taste", font_size=15, color=TEXT_PRIMARY),
    ).arrange(m.DOWN, buff=0.11, aligned_edge=m.LEFT)
    l_col = m.VGroup(l_h, l_items).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT)
    l_col.next_to(l_bar, m.DOWN, buff=0.16, aligned_edge=m.LEFT)

    scene.play(
        m.Create(l_bar),
        m.FadeIn(l_col, shift=m.UP * 0.1),
        run_time=0.65,
    )
    scene.next_slide()

    # Click 3: Right bottom column - Evolving Physicist Skillset + repo footer
    r_bar = m.Line([0.35, -0.92, 0], [6.1, -0.92, 0], stroke_color=EXEC_COLOR, stroke_width=2.4)
    r_h = ui_text("Evolving Physicist Skillset", font_size=18, color=EXEC_COLOR, weight=m.BOLD)
    r_items = m.VGroup(
        ui_text("Mathematica retired manual integral tables.", font_size=15, color=TEXT_MUTED),
        ui_text("Verifiable LLM agents shift value toward:", font_size=15, color=TEXT_PRIMARY),
        ui_text("Precise specification, physical intuition,\nand independent verification.", font_size=15, color=MATH_YELLOW, weight=m.SEMIBOLD),
    ).arrange(m.DOWN, buff=0.11, aligned_edge=m.LEFT)
    r_col = m.VGroup(r_h, r_items).arrange(m.DOWN, buff=0.14, aligned_edge=m.LEFT)
    r_col.next_to(r_bar, m.DOWN, buff=0.16, aligned_edge=m.LEFT)

    footer = make_pill(
        "github.com/carlosm-silva/damped-nonlinear-pendulum-exact-series",
        color=TEAL_ACCENT,
        fill_color="#091D1A",
        font_size=14,
    ).move_to([0, -3.32, 0])

    scene.play(
        m.Create(r_bar),
        m.FadeIn(r_col, shift=m.UP * 0.1),
        run_time=0.65,
    )
    scene.play(m.FadeIn(footer, shift=m.UP * 0.08), run_time=0.45)

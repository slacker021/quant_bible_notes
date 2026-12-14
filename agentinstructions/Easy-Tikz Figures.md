This document provides more detail for proper use of the Easy-TikZ Obsidian plugin used to render SVGs for visualizing various mathematical phenomena. All figures generated are to use this plugin, as alternatives (e.g. TikZJax or external visual rendering into PNGs) are clunky and time-consuming. This plugin is meant to make generating SVG visuals much easier and less time-consuming, with said visuals even being interactive via slide bars. 

---
# Why Easy-Tikz & Leveraging Its Full Capabilities?
Easy-Tikz blocks render natively as crisp SVGs directly inside Obsidian Markdown—without a LaTeX preamble, external compiler, TikZJax, or low-resolution PNG assets. Every figure also supports live interactive sliders and clean LaTeX (`pgfplots`) export. 

Easy-Tikz is not to be treated as a crippled subset of raw LaTeX `\draw` commands by building everything out of manual line segments. Leverage its high-level mathematical and 3D primitives:
- **2D Function & Curve Plotting:** `plot f(x) = ...`, parametric `plot c(t) = (x(t), y(t))`, polar `plot r(theta) = ...`, and implicit equations (`draw (x - h)^2 + (y - k)^2 = r^2`, `draw the level curves of ...`).
- **Shaded Regions & Areas:** `shade where ...` with `opacity`, `shade between f and g ...`, and `shade under f ...`.
- **Probability & Calculus:** Built-in distributions (`normal`, `t`, `chi-square`, `exponential`, `uniform`, `binomial`, `poisson`, `gamma`, `beta`) with `shade P(...)`, plus Riemann sums and slope fields.
- **3D & Linear Algebra:** `3d` mode with `cube` or `box`, height-shaded or colormapped surfaces (`in viridis`), planes (`draw the plane z = h`), 3D vectors/trajectories, and `turning` for interactive rotation.

### Color-Coding Convention
Follow the color order from [[General Writing Guide]] so figures remain visually consistent across chapters:
1. `teal` (first function / primary element)
2. `orange` (second function / secondary element)
3. `green` (third)
4. `red` (fourth)
5. `magenta` (fifth — *use `magenta` in Easy-Tikz, as `pink` is not a supported keyword*)
6. `purple` (sixth)
7. `brown` (seventh)

Structural elements (axes, reference grids, auxiliary guides) use `black` or `gray`. Labels should generally match the color of the object they annotate.

---
# Exact Supported DSL Reference
Every Easy-Tikz figure must use be enclosed in an Easy-TikZ code block, with one statement per line. Options follow a statement after commas (or `|`).

### Chart Setup & 3D Options

| Statement | Purpose & Notes |
| --- | --- |
| `show x from -3 to 3 and y from -4 to 4` | Visible 2D viewport. Always include this first. Formulas allowed (e.g., `0 to 2pi`). |
| `show x from -2 to 2, y from -2 to 2 and z from 0 to 8` | Visible 3D viewport (requires `3d` or a 3D surface/plane). |
| `title ...` | Unquoted title template at top center (e.g., `title Eigenvalue Bounds`). Supports `{var}` and `$...$`. |
| `xlabel ...`, `ylabel ...`, `zlabel ...` | Unquoted axis names (e.g., `xlabel $x$`, `ylabel $f(x)$`). Quote only if containing `\|`. |
| `axes in the middle` / `axes on the edges` / `axes in a box` / `no axes` | Axis placement: origin-crossing (`in the middle`), left/bottom edges (`on the edges`), framed box (`in a box`), or hidden (`no axes`). |
| `with a grid` / `with a minor grid` / `with a fine grid` / `no grid` | Grid style. `grid opacity 0.3` sets grid strength (`0` to `1`). |
| `x numbers every pi/2` / `x numbers at 0 "0", pi "\pi"` / `x numbers off` | Custom tick spacing or labels for `x`, `y`, or `z`. |
| `equal scale` | Forces 1:1 unit aspect ratio (required for circles, orthogonal vectors, and geometry). |
| `size 12 x 8` | Figure aspect and export dimensions in cm (e.g., `12 x 8` or `12 x 6`). |
| `3d` | Enables 3D mode. |
| `cube` / `box 1 x 2 x 0.6` | 3D box proportions (`cube` forces equal visual box sides; `box` sets `x : y : z` ratios). |
| `turning` | Rotates a 3D chart interactively when played in Obsidian. |
| `slider a from -2 to 2, starting at 0.5, in steps of 0.05` | Interactive parameter slider (`starting at` and `in steps of` are optional). |

### Plotting, Drawing, Shading & Labeling

| Construct | Exact Syntax & Supported Options |
| --- | --- |
| **Explicit / Parametric / Polar Plot** | `plot f(x) = x^2 in teal, thick, from x = -2 to 2`<br>`plot c(t) = (cos(t), sin(t)) for t from 0 to 2pi in orange`<br>`plot r(theta) = 1 + cos(theta) in green` |
| **3D Surface** | `plot z = x^2 - y^2 for x from -2 to 2 and y from -2 to 2 in viridis, opacity 0.7, mesh 0.2`<br>Colormaps: `viridis`, `heat`, `cool`, `diverging`, `rainbow`, `greyscale`. Options: `wireframe`, `mesh <0..1>`, `with 40 samples`. |
| **Implicit Curve / Level Curves / Plane** | `draw 2x + 3y = 12 in red, dashed`<br>`draw (x - 1)^2 + (y + 2)^2 = 4 in teal`<br>`draw the level curves of x^2 + y^2 at 1, 3, 6 in gray`<br>`draw the plane z = 3 in orange, opacity 0.25` |
| **Segments, Lines, Arrows, Polygons** | `draw a segment from (0, 0) to (3, 2) in teal, thick`<br>`draw a line from (0, 0) to (2, 1) to (4, 0) in gray, dashed`<br>`draw an arrow from (0, 0) to (2, 1) in orange, thick` (`backwards` reverses head)<br>`draw a double arrow from (0, -1) to (3, -1) in blue`<br>`draw a polygon through (0, 0), (4, 0), (4, 3) in teal, thick` |
| **Shaded Regions** | `shade where x + y <= 4 and x >= 0 and y >= 0 in teal, opacity 0.25`<br>`shade between f and g from x = 0 to 2 in orange, opacity 0.3`<br>Region options: `outlined`, `with a dashed outline`, `not filled`, `with constraint lines`, `numbered`, `pattern dots` (`solid`, `horizontal`, `vertical`, `crosshatch`, `dots`, `north-east`, `north-west`). |
| **Points** | `mark (1, 2), (3, 4) in red, large, with coordinates`<br>`mark (1, 2, 3) in teal` (3D)<br>`mark where f and g cross in blue, labelled "({x:2}, {y:2})"`<br>`mark the corners of R1` / `mark the maximum of 2x + 3y in the region` |
| **Text Labels** | `write "optimum" at (3, 1) in red, above, normal`<br>`write "$\\mathbf{v}$" at (1.1, 0.8) in teal, right` |

### Supported Colors, Thicknesses, Dashes & Anchors
- **Colors (10 exact names):** `black`, `gray`, `red`, `orange`, `brown`, `green`, `teal`, `blue`, `purple`, `magenta`.
- **Thicknesses:** `very thin`, `thin`, `thick`, `very thick`.
- **Dash style:** `dashed` (only `dashed` is supported for lines, curves, segments, and arrows).
- **Point & Text sizes:** `small`, `normal`, `large`.
- **Text anchors (5 exact names):** `center`, `above`, `below`, `left`, `right`.

---
# Forbidden / Unsupported Constructs (and Valid Equivalents)
Never use the forbidden forms on the left; always use the valid Easy-TikZ equivalent on the right:

| Forbidden / Unsupported                                       | Why It Fails                                                                        | Valid Easy-Tikz Equivalent                                                                                                                                                               |
| ------------------------------------------------------------- | ----------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| ```tikz```                                                    | Raw TikZ fence is not parsed as Easy-TikZ                                           | ```easy-tikz```                                                                                                                                                                          |
| `draw a rectangle ...` (`not filled`, `not outlined`)         | `rectangle` is not a DSL shape                                                      | Four `draw a segment from ... to ...` lines, or `draw a polygon through (x1,y1), (x2,y1), (x2,y2), (x1,y2)`                                                                              |
| `draw a circle ...`                                           | `circle` is not a DSL shape                                                         | Implicit `draw (x - h)^2 + (y - k)^2 = r^2` or parametric `plot c(t) = (h + r cos(t), k + r sin(t)) for t from 0 to 2pi`                                                                 |
| `draw a point at (x, y)`                                      | `point` is not a `draw` target                                                      | `mark (x, y)` (or `mark (x, y, z)` in 3D)                                                                                                                                                |
| `axes at the origin` / `axes on the center`                   | Invalid axis-position phrasing                                                      | `axes in the middle` (or `axes on the edges`, `axes in a box`, `no axes`)                                                                                                                |
| `, dotted`                                                    | Only `dashed` is supported                                                          | `, dashed`                                                                                                                                                                               |
| `very light` (or `light`, `pale`)                             | Unsupported modifier                                                                | Use `opacity 0.2` on regions/planes/surfaces, or `gray, very thin` on lines/arrows                                                                                                       |
| `opacity 0.5` on lines, segments, or arrows                   | `opacity` only applies to filled regions, surfaces, planes, bars, and Riemann sums  | Use `gray`, `thin`, or `very thin` for subordinate lines/arrows                                                                                                                          |
| Compound anchors (`above right`, `below left`, `top left`)    | Only 5 single-word anchors exist                                                    | Use `center`, `above`, `below`, `left`, or `right`, and nudge coordinates `(x + dx, y + dy)` if diagonal placement is needed                                                             |
| Outer quotes on `title "..."`, `xlabel "..."`, `ylabel "..."` | These fields are unquoted (`keepsRest`); outer quotes render literal `"` characters | `title Norm Comparison` (unquoted; quote only if containing `\|`)                                                                                                                        |
| Single backslash in `write "$...\text{...}$"`                 | Double-quoted `write` strings unescape `\t`, `\f`, `\n`, `\r`, `\b`                 | **Double backslashes `\\` are mandatory** inside `write "..."`: `write "$\\mathbf{v} = \\frac{1}{2}x$" at (1, 2)`<br>*(Unquoted `title`, `xlabel`, `ylabel`, `zlabel` take single `\`.)* |

---
# Visual & Spatial Guardrails (Anti-"Blind-Coding" Rules)

Writing syntactically valid DSL is necessary but not sufficient. Follow these spatial rules to prevent overlapping labels, clipped titles, and distorted geometry:
1. **Title & Axis Label Length:** Keep `title` to **<= ~52 rendered characters** so it never clips horizontally in a `12 x 8` view. Keep `xlabel`, `ylabel`, and `zlabel` concise (1–3 words or a short math symbol).
2. **`write "..."` Bounding-Box Awareness:** Rendered LaTeX formulas are typically **3–5+ data units wide** (in a `12 x 8` viewport spanning ~10–15 units). Never place a label right next to a parallel line, arrow, or panel border without leaving horizontal/vertical clearance.
   - Understand anchor direction: `left` places the text *to the left* of `(x, y)` (so the right edge of the text touches `(x, y)`), `right` places it *to the right*, `above` above, `below` below, and `center` centered on `(x, y)`.
3. **Axis Tick-Label Clearance:** When `axes in the middle` or `axes on the edges` is active, tick numbers sit directly below the x-axis and to the left of the y-axis. Keep `write` labels, point coordinates, and curve annotations out of those tick bands (or use `x numbers off` / `y numbers off` when tick numbers are unnecessary).
4. **Painter's Order & Collinear Crowding:** Easy-TikZ draws objects in line order. For collinear or overlapping vectors/segments, **draw longer or background arrows first** and shorter foreground arrows last so arrowheads remain visible. Avoid placing distinct vectors within **< 5 degrees** of each other unless zoomed in.
5. **When to Use `equal scale`:**
   - **Always use `equal scale`** for circles, ellipses, rotations, orthogonal projections, unit balls, and geometric proofs so circles stay circular and right angles look like 90°.
   - **Avoid `equal scale`** on non-geometric charts (e.g., probability densities, payoff/P&L profiles, or bar-like plots where x spans `[0, 100]` and y spans `[0, 0.05]`), where forcing 1:1 units compresses the y-axis into a flat line.
6. **Symmetry & Box Centering:** Preserve mathematical symmetry in coordinates and labels (e.g., if `||Bv|| = ||-Bv||`, place mirrored labels symmetrically). When labeling inside a polygon or box, use `, center` at the exact geometric midpoint.

---
# 5. Antigravity Vision & Verification Workflow
Before considering any Easy-Tikz figure finished:
1. **Syntax & Computed-Value Sanity Check:**
   - Verify the fence is ```easy-tikz```, `show` bounds encompass all plotted objects with margin, every `write "..."` uses `\\` for LaTeX commands, `title`/`xlabel`/`ylabel` have no outer quotes, and no forbidden keywords appear.
   - If Obsidian is running with Easy-Tikz's local AI server enabled, validate the block with `POST /tools/check_chart` (and `POST /tools/render_chart`) to confirm zero parser/math errors and verify computed intersections/extrema.
2. **Visual Inspection (for Vision-Equipped Agents):**
   - Inspect the rendered screenshot (or exported SVG/PNG) in Obsidian Preview and check explicitly for:
     - **Title or label clipping** at the top, left, or right edges of the viewport.
     - **Label-on-label or label-on-curve overlaps**, especially for multi-symbol `$...$` formulas.
     - **Tick-label collisions** along `axes in the middle` or `axes on the edges`.
     - **Arrowhead occlusion** on collinear or stacked vectors and **aspect distortion** on geometric figures missing `equal scale`.
   - If any visual defect appears, adjust coordinates, anchors, viewport `show` bounds, or painter's order and re-verify.

# Drop-In Brand Logos & Omega-Being Assets

Place optional custom SVG or PNG assets in this directory to override the built-in vector placeholders automatically (SVG is preferred for crisp scaling and animations):

- **OpenAI (ChatGPT / Codex / GPT):** `openai.svg` or `openai.png`
- **Google Gemini:** `gemini.svg` or `gemini.png`
- **Anthropic Claude:** `claude.svg` or `claude.png`
- **Omega-Being Character (Slide B.3, Chaitin's constant):** `pi_being.svg` or `omega_being.svg` (or `.png`)

When both `.svg` and `.png` exist for an asset, `.svg` takes precedence.
After adding or replacing an asset, re-render the affected slides (or run `make render`).

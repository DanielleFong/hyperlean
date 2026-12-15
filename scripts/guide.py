"""Generate static, deep-linkable technique notes. Counts and links stay reviewable."""

import html
from pathlib import Path

site = Path(__file__).resolve().parents[1] / "site"
groups = [
    (
        "Replay",
        "From bytes to jobs",
        [
            (
                "Pin the input",
                "A fast checker can accidentally solve a smaller problem. We pinned the exact SHA-256, byte size and declaration count for each complete export before timing. Each checker saw the same file, including all dependencies in the export.",
                "/data/matched.json",
            ),
            (
                "Separate startup from replay",
                "The stopwatch starts outside a new process. Inside it we time parsing and index construction separately from verification. We retain both measurements because an agent that starts a worker once pays a different cost from a one-shot verifier.",
                "/data/resident-openai.json",
            ),
            (
                "Freeze the declaration index",
                "The verifier records when each constant and projection table becomes visible. A job at position k sees only the prefix before k. A future theorem cannot silently become evidence for an earlier one.",
                "https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/Cached/StreamIndex.lean",
            ),
            (
                "Parse in parallel",
                "ConLeche splits the export into windows, builds local entries and resolves references across chunks. Its serial path covers cases the parallel parser cannot finish. We use the resulting declarations to build the index once.",
                "https://github.com/leanprover/con-leche/blob/442df7edad19516790536bd8b7d495c2ad08b884/ConLeche/Driver/StreamParse.lean",
            ),
            (
                "Prove job coverage",
                "Scheduling can reorder checks without changing their input environments. The scheduler proof accounts for every job, including repetitions. A faster result that silently dropped one job would violate this obligation.",
                "LeanSquared/Parallel.lean",
            ),
            (
                "Keep speculative insertion provisional",
                "Our modified C++ path predicts a later state while workers check declarations against earlier states. Workers must finish and the generated constants must pass an audit. The post-state correspondence proof is still open, so this path stays experimental.",
                "/data/openai-dispatch.json",
            ),
            (
                "Pack the object graph",
                "The native experiment stores a private representation of the decoded declarations. A second parse compares names, levels, types, proof values and recursor rules before reuse. The first-use cost includes creating and attesting the image.",
                "/data/alpoge-dispatch.json",
            ),
            (
                "Authenticate the same descriptors",
                "We clone files privately and read the same descriptors that were hashed. The 4.57 GB Anthropic export exceeded a one-call 32-bit digest length. We switched to incremental SHA-256 updates over the complete file.",
                "/data/anthropic-dispatch.json",
            ),
        ],
    ),
    (
        "Search",
        "Learning reduction order",
        [
            (
                "Observe an early prefix",
                "The learned dispatcher watches the prefix ending on entry to the 64th core conversion call. Short checks retain ordinary order. This prevents the model from seeing future runtime or the final answer.",
                "experiments/reducer/trace.h",
            ),
            (
                "Collect eight counters",
                "Features include head reduction, inference, projection, delta reduction, argument comparison, binders, unfolding and allocation. We exclude theorem names and corpus IDs so the decision uses work observed so far.",
                "experiments/learning/dataset.py",
            ),
            (
                "Replay four actions",
                "Hold the proof, statement and declaration prefix fixed. Run stock, compare projected fields first, unfold earlier, or combine the two alternatives. Each alternative starts with fresh checker state.",
                "/traces/",
            ),
            (
                "Group duplicate terms",
                "Terms that share a type-and-body fingerprint stay together when splitting the data. Otherwise a validation result can reward memorizing the same term under a second name.",
                "experiments/learning/dataset.py",
            ),
            (
                "Charge failed guesses",
                "A failed speculative conversion costs the work already spent plus a fresh stock retry. Training minimizes allocation ticks, a proxy for checker work. Wall time is tested independently.",
                "experiments/learning/refit.py",
            ),
            (
                "Greedily add exceptions",
                "Search counter thresholds and prepend a rule only when it improves the objective. The pilot lost 0.049% on validation. The wide run searched 62 candidates and saved 1.63%. The final sample searched 100 candidates and selected six rules.",
                "/data/giant.json",
            ),
            (
                "Test the expensive tail",
                "The learned policy lost 4.94% on 152 expensive OpenAI terms, lost 0.81% on 422 ABC terms and saved 0.51% on 1,114 Anthropic terms. Those are allocation ticks. The headroom from choosing the best of four after the fact was only about 5–7% on these sets.",
                "/data/learning-results.json",
            ),
            (
                "Bound the speculative step",
                "A whole-theorem budget can trigger a restart even after the dispatcher picked stock. Moving the budget to the additional field comparison removed three observed retries. One Anthropic example still spent about 79% more ticks.",
                "/traces/",
            ),
        ],
    ),
    (
        "Sharing",
        "Shared work, isolated state",
        [
            (
                "Retain a verified base",
                "The base worker checks every record and holds the resulting immutable index. Each client supplies a new export fragment with its own numeric IDs. References to existing declarations go through their names.",
                "Main.lean",
            ),
            (
                "Coalesce simultaneous reads",
                "The broker keys outstanding checks by the exact parent handle and fragment. Thirty-two clients asking the same question shared one check. The in-flight result is removed after completion.",
                "swarm.py",
            ),
            (
                "Fork transactionally",
                "A fork checks its records in order, extending only after each success. A bad declaration discards the tentative branch. The parent remains available, and a sibling never inherits the failed attempt.",
                "HyperLean/Cache.lean",
            ),
            (
                "Carry the history proof",
                "An authorized session originates in a complete set of verified jobs or a checked extension. The rooted theorem reconstructs the exact sequence of parsed fragments that led to a positive answer.",
                "HyperLean/Provenance.lean",
            ),
            (
                "Prepare children independently",
                "An application can reuse a checked function, an argument and a conversion without reusing the whole application. The result type must still be instantiated with the actual argument. The equality theorem includes refusals.",
                "ProofGate/Semantics/Reuse.lean",
            ),
            (
                "Compare the dependency closure",
                "Across the three complete exports, 27,200 theorem records matched exactly. Only 254 survived the requirement that every dependency also match. Compute closure before considering any cross-project reuse.",
                "/data/overlap.json",
            ),
            (
                "Erase binder differences carefully",
                "The structural comparator checks expression constructors, de Bruijn indices and levels. Under a fixed verified parent, two accepted binder-only variants translate to the same reference expression. A matching name alone never licenses transfer.",
                "HyperLean/Binder.lean",
            ),
            (
                "Fit the working set",
                "In a separate slean worker, raising the session exponent from 18 to 19 doubled the value budget. Reusing the worker across 1,024 competing chamber proofs saved time. Both invalid candidates still had to be identified.",
                "experiments/swarm.rs",
            ),
        ],
    ),
    (
        "Limits",
        "Hardware and correctness",
        [
            (
                "Schedule by measured cost",
                "We divided a dependency-ordered stream into contiguous windows, isolated very expensive declarations and tried the heaviest windows first. The experimental Nano-Lean fork improved one Anthropic run and regressed on another. Peak memory fell across all three inputs.",
                "experiments/scheduler/schedule.rs",
            ),
            (
                "Model lazy forcing",
                "A successful first evaluation publishes a result pointer. Later forces can read that value. The model tracks live closures through nested calls and exceptions so a failed evaluation never publishes an unverified outer result.",
                "LeanSquared/KernelProof/ForceLoop.lean",
            ),
            (
                "Audit the probe window",
                "The native call cache searches eight positions. After eight collisions it can write to a ninth position the next identical lookup never visits. A private alternate kept replacement inside the visible window. Eviction can still cost other callers.",
                "LeanSquared/KernelProof/Heap.lean",
            ),
            (
                "Preserve constructor fields",
                "A recursor selects the matching rule, substitutes universe parameters, then passes constructor fields and trailing arguments. Our model tracks the 128-slot stack transformation and falls back when a valid term exceeds capacity.",
                "LeanSquared/KernelProof/Recursor.lean",
            ),
            (
                "Reject a poisoned proposal",
                "The producer can suggest an unfolding, a literal operation or a reduced expression. A validator recomputes an allowed reference step and compares the result. Unsupported advice cannot authorize conversion.",
                "ProofGate/Semantics/Validation.lean",
            ),
            (
                "Run sparse edits in a browser",
                "WASM and WebGPU generated substitution scripts for 1,203 beta and let reductions. Lean re-instantiated the expressions and rejected 36 deliberately corrupted packets. Another 167 cases reached the bounded fallback.",
                "/lab/",
            ),
            (
                "Count the transfer cost",
                "On the RTX PRO 6000 Blackwell, a resident OpenAI scope audit took 7.97 ms versus 28.89 ms on eight CPU threads. Upload alone took 44.99 ms. The audit checks expression scope and reference structure, one small part of kernel verification.",
                "/data/scope.jsonl",
            ),
            (
                "Challenge the boundary",
                "Stock Lean and HyperLean both accepted an inductive with a let in its recursive index. Contracting the let inside the exported rule changed stock’s answer while HyperLean still accepted it. Equal mathematical expressions can have different serialized acceptance requirements.",
                "/data/recursor-check.json",
            ),
        ],
    ),
]
assert len(groups) == 4 and all(len(g[2]) == 8 for g in groups)
home = (site / "index.html").read_text()
head = (
    home.split('<main id="main">')[0]
    .replace(
        "HyperLean — Shared proof checking for Lean 4",
        "32 techniques for Lean verification · HyperLean",
    )
    .replace(
        'rel="canonical" href="https://hyperlean.dev/"',
        'rel="canonical" href="https://hyperlean.dev/methods/"',
    )
    .replace('href="#', 'href="/#')
    .replace('use href="/#', 'use href="#')
    .replace('href="/#main"', 'href="#main"')
)
head = head.replace('<script type="module" src="/art.js"></script>', "").replace(
    'src="/app.js"', 'src="/methods/guide.js"'
)
body = [
    """<main id="main" class="wrap field">
<div class="sectiontag">Research / Field guide</div><h1>32 techniques.<br><em>One checker.</em></h1>
<p>What we shipped, what we tested, and where the gains disappeared. Open any note for its implementation or experiment. The research forks stay separate from the verified worker.</p>
<div class="categories"><button aria-pressed="true" data-group="all">All 32</button>"""
]
for category, _, _ in groups:
    body.append(
        f'<button aria-pressed="false" data-group="{category}">{category}</button>'
    )
body.append("</div>")
for i, (cat, title, notes) in enumerate(groups):
    body.append(f'<section data-section="{cat}"><h2>{title}</h2>')
    for j, (name, summary, link) in enumerate(notes):
        if not link.startswith(("/", "https://")):
            link = "https://github.com/DanielleFong/hyperlean/blob/main/" + link
        index = f"{8 * i + j + 1:02d}"
        body.append(
            f'<details class="method" id="note-{index}"><summary><span>{index}</span>{html.escape(name)}</summary><div><p>{html.escape(summary)}</p><a class="textlink" href="{link}">{"Open evidence" if "/data/" in link else "Open lab" if link.startswith("/") else "View source"} ↗</a></div></details>'
        )
    body.append("</section>")
body.append("</main>" + home.split("</main>")[1])
(site / "methods/index.html").write_text(head + "\n".join(body))

# Nonexistence of a Pair of Orthogonal Latin Squares of Order 6 (`TD(4, 6)`) — Lean 4 Formalization (Stinson 1984)

Self-contained Lean 4 + Mathlib (`v4.36.0`) formalization of **Euler's 36 Officers Problem** — the nonexistence of a transversal design `TD(4, 6)` and, equivalently, the nonexistence of a pair of mutually orthogonal Latin squares of order 6 — following Douglas R. Stinson's short combinatorial proof (*A Short Proof of the Nonexistence of a Pair of Orthogonal Latin Squares of Order Six*, J. Combin. Theory Ser. A **36** (1984), 373–376, DOI: `10.1016/0097-3165(84)90046-3`).

This formalization was created and kernel-verified with AI assistance (Gemini) by **Hirofumi Nakano** under the **Apache-2.0** license, structured in Palomar-compatible format (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`).

## Main Theorems

Declared in `Challenge.lean` (60 lines, statement-only surface) and proved unconditionally in `Solution.lean` (2,102 lines):

```lean
theorem Stinson1984.TD46.not_nonempty_td46 : ¬ Nonempty TD46

theorem Stinson1984.not_exists_orthogonal_latin_squares_six :
    ¬ ∃ (L₁ L₂ : Fin 6 → Fin 6 → Fin 6),
      IsLatinSquare L₁ ∧ IsLatinSquare L₂ ∧ AreOrthogonal L₁ L₂
```

## Verification Summary

| Metric | Verified Result |
| :--- | :--- |
| Lean / Mathlib Toolchain | `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0` |
| Source Size | **60 lines** (`Challenge.lean`) + **2,102 lines** (`Solution.lean`) |
| Clean Build Time | **20 s** total (`Challenge`: 0.7 s, `Solution`: 18 s) |
| Errors / Warnings (`Solution.lean`) | **0 errors / 0 warnings** (`-DwarningAsError=true`) |
| `sorry` / `admit` / `native_decide` / `axiom` / `unsafe` in `Solution.lean` | **0** (pure kernel-checked proof; zero brute-force reflection) |
| Axioms (`#print axioms`) | **`[propext, Classical.choice, Quot.sound]`** (standard 3 axioms only) |
| License / Authors | `Apache-2.0` / Hirofumi Nakano (AI-assisted formalization) |

### `#print axioms` Output

```text
'Stinson1984.TD46.not_nonempty_td46' depends on axioms: [propext, Classical.choice, Quot.sound]
'Stinson1984.not_exists_orthogonal_latin_squares_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Outline (Stinson 1984, Lemmas 1–5)

1. **PBD $P$ and $\mathbb{F}_2$ Rank Bound (`exists_evenSubset_not_evenGroupUnion`)**:
   Form the 24-point, 40-block pairwise balanced design $P$ (4 group blocks of size 6 + 36 transversal blocks of size 4). Every row of its $24 \times 40$ incidence matrix $M$ over $\mathbb{F}_2$ has dot product $1$ with every row, yielding $\mathrm{rank}_{\mathbb{F}_2}(M) \le 20$ and $\dim \ker(M^\top) \ge 4$, hence $|\ker(M^\top)| \ge 16 > 8$. Therefore there exists an even subset $Y \subseteq X$ that is not a union of an even number of groups.
2. **Double Counting (`evenSubset_double_counting`, `evenSubset_card_eq_eight_or_twelve`)**:
   For any even subset $Y$ of size $m$, $8(b_4 + 3 b_6) + 8m = m^2$, so any nonempty even subset with $|Y| \le 12$ has $|Y| \in \{8, 12\}$.
3. **Graph $H$ on $X \setminus Y$ for $|Y| = 8$ (`existsUnique_hAdj_in_group`, `hAdj_triangle_free`)**:
   Every block meets $Y$ in $0$ or $2$ points. Defining adjacency in $H$ on $X \setminus Y$ by blocks meeting $Y$ in $2$ points gives a triangle-free 3-regular graph with a unique neighbor in each other group.
4. **Property (A) & Forcing (`property_A`, `no_evenSubset_eight`)**:
   A $2 \times 2 \times 2$ pigeonhole argument shows the 3 $H$-neighbors of any vertex cannot lie in a single transversal block, which forces a contradiction.
5. **Eliminating $|Y| = 12$ & MOLS(6) Equivalence (`no_evenSubset_twelve_not_groupUnion`, `not_nonempty_td46`, `not_exists_orthogonal_latin_squares_six`)**:
   If $|Y| = 12$ is not a union of two groups, taking the symmetric difference with two suitably chosen groups yields an even subset of size $4$ or $8$, contradicting Lemmas 2 and 4. Finally, any pair of mutually orthogonal Latin squares of order 6 induces a `TD(4, 6)`, proving Euler's 36 Officers Problem.

## Reproducing the Build & Audit

```bash
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
```

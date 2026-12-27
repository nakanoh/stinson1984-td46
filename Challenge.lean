/-
Copyright 2026 Hirofumi Nakano.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Logic.Function.Basic

/-!
# Nonexistence of a Pair of Orthogonal Latin Squares of Order 6 (`TD(4, 6)`) — Challenge

Statement-only surface for Palomar Comparator verification of **Euler's 36 Officers Problem**
following Douglas R. Stinson's short combinatorial proof (*A Short Proof of the Nonexistence
of a Pair of Orthogonal Latin Squares of Order Six*, J. Combin. Theory Ser. A **36** (1984),
373–376).
-/

@[expose] public section

namespace Stinson1984

/-- A transversal design `TD(4, 6)`: 36 blocks of size 4 across 4 groups of size 6 such that
every pair of points from distinct groups lies in a unique block. -/
structure TD46 where
  blk : Fin 36 → Fin 4 → Fin 6
  unique_pair : ∀ (g₁ g₂ : Fin 4), g₁ ≠ g₂ → ∀ (x₁ x₂ : Fin 6),
    ∃! b : Fin 36, blk b g₁ = x₁ ∧ blk b g₂ = x₂

/-- A Latin square of order `n`: every row and every column is a bijection `Fin n → Fin n`. -/
def IsLatinSquare {n : Nat} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))

/-- Two squares of order `n` are mutually orthogonal if the pair map `(i, j) ↦ (L₁ i j, L₂ i j)`
is a bijection on `Fin n × Fin n`. -/
def AreOrthogonal {n : Nat} (L₁ L₂ : Fin n → Fin n → Fin n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (L₁ p.1 p.2, L₂ p.1 p.2))

/-- **Stinson (1984) Main Theorem**: There does not exist a transversal design `TD(4, 6)`. -/
theorem TD46.not_nonempty_td46 : ¬ Nonempty TD46 := by
  sorry

/-- **Euler's 36 Officers Problem (Stinson 1984)**:
There does not exist a pair of mutually orthogonal Latin squares of order 6. -/
theorem not_exists_orthogonal_latin_squares_six :
    ¬ ∃ (L₁ L₂ : Fin 6 → Fin 6 → Fin 6),
      IsLatinSquare L₁ ∧ IsLatinSquare L₂ ∧ AreOrthogonal L₁ L₂ := by
  sorry

end Stinson1984

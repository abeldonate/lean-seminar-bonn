import Mathlib

/-
Seminar notes: equality, transparency, and modules in Lean.

Roadmap:
1. Syntactic equality (same expression as written)
2. Definitional equality (same after computation/unfolding)
3. Propositional equality (requires a proof term)
4. Heterogeneous equality (HEq)
5. Transparency and reducibility attributes
6. Modules and API boundaries

Important distinction:
- Definitional equality itself is transitive.
- Apparent non-transitivity usually comes from elaboration details:
  metavariables, unification order, or changing transparency mode.
-/

/-! ## 1) Syntactic equality -/

-- These two sides are literally the same expression shape after parsing.
example : (1 + 1 : Nat) = 1 + 1 := by
  rfl

-- This one also closes by rfl, but for a different reason: computation.
-- So this is better viewed as definitional equality.
example : (1 + 1 : Nat) = 2 := by
  rfl

/-! ## 2) Definitional equality (defeq / judgmental equality) -/

-- Custom recursive definition.
def factorial : Nat → Nat :=
  Nat.rec 1 (fun n nFactorial => (n + 1) * nFactorial)

-- Lean computes both sides to the same normal form.
example : factorial 5 = 120 := by
  rfl

-- Definitional equality is accepted by the kernel during type-checking.
-- No explicit proof term is needed in many places because conversion handles it.
def two : Nat := 1 + 1
example : Nat := two

/-! ## 3) Propositional equality (=) -/

-- Propositional equalities are values in Prop and can require proof steps.
example : True = ¬False := by
  simp

-- Extensional equality of functions is usually propositional, not definitional.
example : (fun n : Nat => n + 0) = (fun n : Nat => n) := by
  funext n
  simp

/-! ## 4) Heterogeneous equality (HEq) -/

-- HEq can compare terms across (possibly) different types.
-- In simple reflexive cases, rfl still works.
example : (fun n : Nat => 0) = (0 : Nat) := by rfl

/-! ## 5) Transparency and reducibility -/

-- Unfolding all definitions all the time is too expensive,
-- so Lean controls unfolding with transparency modes and reducibility status.

-- semireducible is the default status.
def addOne (n : Nat) : Nat := n + 1

-- reducible definitions are unfolded aggressively.
@[reducible] def addTwo (n : Nat) : Nat := addOne (addOne n)

-- irreducible definitions are protected from unfolding by default.
@[irreducible] def hiddenAddTwo (n : Nat) : Nat := n + 2

-- A reducible wrapper unfolds directly.
example : addTwo 3 = 5 := by
  rfl

-- We can still unfold an irreducible definition explicitly.
example : hiddenAddTwo 3 = 5 := by
  unfold hiddenAddTwo
  rfl

-- Practical intuition:
-- rw/simp can use proven lemmas about a symbol even when the symbol is not unfolded.
-- Definitional equality is about computation; rewriting is about equalities you provide.

/-! ## 6) Modules (Lean 4.27+) -/

-- Modules strengthen file/build boundaries and public/private API separation.
-- A source file can start with `module ...`.
-- Module files import modules (not arbitrary files), improving dependency hygiene.

-- Typical workflow in this repository:
-- 1) Put foundational declarations in one module/file.
-- 2) Import that module from later seminar files.
-- 3) Expose only the intended API; keep helper declarations private where possible.

-- Minimal import example in a file header:
--   module LeanSeminarBonn.Topic
--   import LeanSeminarBonn.Basic

-- This makes boundaries explicit and scales better for larger projects.

-- More about modules: https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/

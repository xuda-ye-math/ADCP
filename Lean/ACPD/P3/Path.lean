import Mathlib

/-!
# Cartesian powers of the three-vertex path

A vertex is a ternary word. The middle letter is 1. Adjacency means changing a
single coordinate between the middle letter and either endpoint.
-/
noncomputable section
open Filter
namespace ACPD

abbrev Word (n : ℕ) := Fin n → Fin 3

def Adj {n : ℕ} (x y : Word n) : Prop :=
  ∃ i : Fin n, (x i = 1 ↔ y i ≠ 1) ∧ ∀ j, j ≠ i → x j = y j

def Touch {n : ℕ} (x y : Word n) : Prop := x = y ∨ Adj x y

def Dominates {n : ℕ} (S : Finset (Word n)) : Prop :=
  ∀ x, ∃ y ∈ S, Touch x y

theorem domExists (n : ℕ) :
    ∃ k : ℕ, ∃ S : Finset (Word n), Dominates S ∧ S.card = k :=
  ⟨_, Finset.univ, fun x => ⟨x, Finset.mem_univ x, Or.inl rfl⟩, rfl⟩

open scoped Classical in
def gamma (n : ℕ) : ℕ := Nat.find (domExists n)

theorem gamma_spec (n : ℕ) :
    ∃ S : Finset (Word n), Dominates S ∧ S.card = gamma n := by
  classical
  exact Nat.find_spec (domExists n)

theorem gamma_le {n : ℕ} {S : Finset (Word n)} (hS : Dominates S) :
    gamma n ≤ S.card := by
  classical
  exact Nat.find_min' (domExists n) ⟨S, hS, rfl⟩

@[simp] theorem card_word (n : ℕ) : Fintype.card (Word n) = 3 ^ n := by
  simp [Word]

def density (n : ℕ) : ℝ := (1 + (4:ℝ) * n / 3) * gamma n / 3 ^ n

def Sees {b Q : ℕ} (C : Word b → Fin Q) (x : Word b) (c : Fin Q) : Prop :=
  ∃ y, Adj x y ∧ C y = c

open scoped Classical in
def missing {b Q : ℕ} (C : Word b → Fin Q) : ℕ :=
  (Finset.univ.filter (fun p : Word b × Fin Q => ¬ Sees C p.1 p.2)).card

def GoodPrefix (b : ℕ) (ε : ℝ) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ ∃ C : Word b → Fin Q,
    (4 / 3 - ε) * b ≤ (Q : ℝ) ∧ (missing C : ℝ) ≤ ε * b * 3 ^ b

def PrefixSupply : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, 0 < B →
    ∀ᶠ j : ℕ in atTop, GoodPrefix (B * 2 ^ j) ε

end ACPD

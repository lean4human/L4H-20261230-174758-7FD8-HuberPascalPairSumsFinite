import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

def pascalPairCount (n : ℕ) : ℕ :=
  let half := Finset.range (n / 2 + 1)
  let admissible := (half.product half).filter fun ij => ij.1 ≤ ij.2
  (admissible.image fun ij => n.choose ij.1 + n.choose ij.2).card

def huberRows (n : ℕ) : Prop :=
  n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
    ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, n ≤ 1000 →
    (huberRows n → pascalPairCount n + 1 = (n / 2 + 2).choose 2) ∧
    (¬ huberRows n → pascalPairCount n = (n / 2 + 2).choose 2) ∧
    ∀ i r s j : ℕ, i < r → r ≤ s → s < j → j ≤ n / 2 →
      n.choose i + n.choose j = n.choose r + n.choose s →
        r - i ≤ 3 ∧ s - r ≤ 1 ∧ j - s ≤ 2

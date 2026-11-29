import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75015 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742631 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [6, 10]⟩,
      ⟨.or, [7, 12]⟩], 13⟩, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> decide
  · decide +kernel

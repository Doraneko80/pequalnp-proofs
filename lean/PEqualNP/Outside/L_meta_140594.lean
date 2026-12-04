import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140594_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_140594_aux

theorem PEqualNP.Outside.L_meta_140594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072350641920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140594_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_140594_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

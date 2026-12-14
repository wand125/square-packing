import MeshSquare
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Constructions.SumProd

/-! Matching constructions by taking an arbitrary subfamily of an
axis-parallel grid of closed squares. -/
noncomputable section
namespace Stagger
variable {m k n : ℕ} {a W H x : ℝ}

def tile (a : ℝ) (i j : ℕ) : Square :=
  ⟨a*(i+1/2), a*(j+1/2), 1, 0, by norm_num⟩

theorem tile_box (a : ℝ) (i j : ℕ) :
    (tile a i j).box a =
    Set.Icc (a*i) (a*(i+1)) ×ˢ Set.Icc (a*j) (a*(j+1)) := by
  ext u
  simp only [Square.box,tile,Set.mem_setOf_eq,Set.mem_prod,Set.mem_Icc,neg_zero,
    zero_mul,zero_add,add_zero,one_mul,abs_le]
  constructor
  · rintro ⟨⟨b,c⟩,d,e⟩
    exact ⟨⟨by linarith only [b],by linarith only [c]⟩,by linarith only [d],by linarith only [e]⟩
  · rintro ⟨⟨b,c⟩,d,e⟩
    exact ⟨⟨by linarith only [b],by linarith only [c]⟩,by linarith only [d],by linarith only [e]⟩

theorem in_range (ha : 0 < a) (hw : a*m ≤ W) (i : Fin m)
    (u : x ∈ Set.Icc (a*i.val) (a*(i.val+1))) : x ∈ Set.Icc 0 W := by
  have t : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  exact ⟨le_trans (by positivity) u.1,u.2.trans ((mul_le_mul_of_nonneg_left t ha.le).trans hw)⟩

theorem unique_index {i j : Fin m} (ha : 0 < a)
    (u : x ∈ Set.Ioo (a*i.val) (a*(i.val+1))) (v : x ∈ Set.Ioo (a*j.val) (a*(j.val+1))) :
    i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with p|p|p
  · have ij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast p
    linarith only [mul_le_mul_of_nonneg_left ij ha.le,u.2,v.1]
  · exact p
  · have ji : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast p
    linarith only [mul_le_mul_of_nonneg_left ji ha.le,v.2,u.1]

theorem grid_upper (ha : 0 < a) (hw : a*m ≤ W) (hz : a*k ≤ H)
    (size : n ≤ m*k) : ∃ S : Fin n → Square, Packing a W H S := by
  have t : Fintype.card (Fin n) ≤ Fintype.card (Fin m × Fin k) := by simpa
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le t
  refine ⟨fun u => tile a (f u).1.val (f u).2.val,?_,?_⟩
  · intro u
    rw [tile_box]
    intro r h
    exact ⟨in_range ha hw (f u).1 h.1,in_range ha hz (f u).2 h.2⟩
  · intro u v uv
    rw [tile_box,tile_box,interior_prod_eq,interior_prod_eq,interior_Icc,interior_Icc,
      interior_Icc,interior_Icc]
    refine Set.disjoint_left.mpr ?_
    intro r s t
    apply uv
    apply f.injective
    exact Prod.ext (unique_index ha s.1 t.1) (unique_index ha s.2 t.2)

end Stagger

import Binary57.PairNormalBase
import Binary57.ScalarSeven
import Binary57.ScalarSplit
namespace Binary57.LocalPrices
open BinaryBasics CodeArithmetic PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def slice (a:Fin 6) : (Word 5×F)≃ₗ[F] Word 6 where
  toFun u := Fin.insertNth (α:=fun _=>F) a u.2 u.1
  invFun x := (Fin.removeNth (α:=fun _=>F) a x,x a)
  left_inv u := by
    apply Prod.ext <;> simp
  right_inv x := Fin.insertNth_self_removeNth _ _
  map_add' u v := by
    funext i
    refine Fin.succAboveCases a ?_ (fun j=>?_) i <;> simp
  map_smul' c u := by
    funext i
    refine Fin.succAboveCases a ?_ (fun j=>?_) i <;> simp

def point (i:Fin 63):Word 6:=pt (i.val+1)
theorem index_lt : ∀ x:Word 6,idx x<64:=by decide +kernel
theorem index0 : idx (0:Word 6)=0:=by decide
theorem index_pt : ∀ x:Fin 64,idx (pt x.val)=x.val:=by decide +kernel
theorem point_ne : ∀ i:Fin 63,point i≠0:=by decide +kernel
theorem pointIndex : ∀ i:Fin 63, idx (point i)=i.val+1:=by decide +kernel

def nonzeroEquiv : Fin 63 ≃ {x:Word 6 // x∈(Finset.univ.erase 0 : Finset (Word 6))} where
  toFun i := ⟨point i, Finset.mem_erase.mpr ⟨point_ne i,Finset.mem_univ _⟩⟩
  invFun x := ⟨idx x.val-1,by have u:=index_lt x.val; omega⟩
  left_inv i := Fin.ext (by change idx (point i)-1=i.val; rw [pointIndex]; omega)
  right_inv x := by
    apply Subtype.ext
    have h : 0 < idx x.val:=by
      by_contra! a
      have e:idx x.val=0:=Nat.eq_zero_of_le_zero a
      have hk:=pt_idx x.val; rw [e] at hk
      exact (Finset.mem_erase.mp x.property).1 (hk.symm.trans (by decide))
    change pt (idx x.val-1+1)=x.val
    rw [show idx x.val-1+1=idx x.val by omega,pt_idx]

theorem sum_nonzero (f:Word 6→ℤ) : (∑ i:Fin 63,f (point i))=∑ x∈Finset.univ.erase 0,f x := by
  have h:=Equiv.sum_comp nonzeroEquiv (fun x=>f x.val)
  exact h.trans (Finset.sum_coe_sort _ _)

def idx5 (x:Word 5):ℕ:=∑ i:Fin 5,(x i).val*2^i.val
def mask16 (n:ℕ):Word 16:=fun i=>if n.testBit i.val then 1 else 0
def idx16 (b:Word 16):ℕ := ∑ i:Fin 16,(b i).val*2^i.val

def charSign (p:ℕ) (i:Fin 63):ℤ:=
  if ScalarSeven.parity (p &&& (i.val+1)) 6=0 then 1 else -1

theorem char_sign : ∀ p:Fin 64,∀ i:Fin 63,charSign p.val i=sign (dot (pt p.val) (point i)) := by
  decide +kernel
end Binary57.LocalPrices

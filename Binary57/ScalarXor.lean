import Binary57.JointLocalOrder
import Binary57.ScalarFamilyClassify
import Binary57.EvenLossExcess
namespace Binary57.LocalPrices
open Binary58 BinaryBasics CodeArithmetic Chart Marks PairNormal ScalarLinear JointCheck
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def featureSubsets (i:Fin 16):Finset (Word 5) :=
  Finset.univ.filter (fun x=> ∀ j:Fin 5,x j≠0→(coefficients5 i).testBit j.val)

theorem subset_matrix : ∀ i j:Fin 16,(∑ x∈featureSubsets i,features x j)=(if i=j then 1 else 0) :=
  by decide +kernel

theorem extract_coeff (a:Word 16) (i:Fin 16):
    (∑ x∈featureSubsets i,poly a x)=a i := by
  simp only [poly,dot]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,subset_matrix,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem coeff_sum {a b c:Word 16} (h:∀ x:Word 5,poly a x+poly b x+poly c x=0):
    ∀ j:Fin 16,a j+b j+c j=0:=by
  intro j
  have e:=Finset.sum_congr (s₁:=featureSubsets j) rfl (fun x _=>h x)
  simp only [Finset.sum_add_distrib,extract_coeff,Finset.sum_const_zero] at e
  exact e

theorem masks_xor (a b c:ℕ) (ha:a<2^16) (hb:b<2^16) (hc:c<2^16)
    (eq:∀ i:Fin 16,mask16 a i+mask16 b i+mask16 c i=0) :
    c=a^^^b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases lo:i<16
  · have h:=eq ⟨i,lo⟩
    change (if a.testBit i then (1:F) else 0)+(if b.testBit i then 1 else 0)+
      (if c.testBit i then 1 else 0)=0 at h
    exact (by decide : ∀ x y z:Bool,(if x then (1:F) else 0)+(if y then 1 else 0)+
      (if z then 1 else 0)=0→z=Bool.xor x y) _ _ _ h
  · have up:2^16≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hc.trans_le up),
      Nat.testBit_eq_false_of_lt (ha.trans_le up),Nat.testBit_eq_false_of_lt (hb.trans_le up)]
    rfl

variable {C:BinaryCode 57} {D:Chart C 6 2} {r d:ℕ} {A:ScalarFamily r d}

theorem fit_xor (M:MassModel D A.mass) (V:A.Valid) (perm:Equiv.Perm (Fin 3))
    (P:∀ g:Fin 3,Fit M (A.slice V) A.side (threeDirections (perm g)))
    (b:Fin 3→ℕ) (small:∀ g,b g<2^16) (coeff:∀ g,(P g).coeff=mask16 (b g)) :
    b 2=(b 0)^^^(b 1) := by
  have sum (x:Word 5):
      poly (mask16 (b 0)) x+poly (mask16 (b 1)) x+poly (mask16 (b 2)) x=0 := by
    let y:Word 6:=A.slice V (x,A.side)
    let t (g:Fin 3):F:=D.halfMass (M.coord y) (threeDirections g)
    have e (g:Fin 3):poly (mask16 (b g)) x=t (perm g) := by
      rw [←coeff]
      have h:((P g).half y:F)=poly (P g).coeff x:=(P g).even_coeff x
      rw [←h]
      by_cases yy:y=0
      · unfold t
        rw [yy,(P g).half_zero]
      · rcases (P g).orient y with z|z
        · rw [z]
        · have parity:(A.mass y:F)=0:=V.parityEven x
          rw [z,Int.cast_sub,parity,zero_sub]
          exact (by decide : ∀ u:F,-u=u) _
    have g:=Equiv.sum_comp perm t
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at g
    rw [e 0,e 1,e 2,g]
    exact three_bits M y
  exact masks_xor _ _ _ (small 0) (small 1) (small 2) (coeff_sum sum)

end Binary57.LocalPrices

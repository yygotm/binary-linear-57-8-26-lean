import Binary57.NineZeroChecks
import Binary57.TwoBitLabels
namespace Binary57.NineZero
open Binary58 BinaryBasics CodeArithmetic Isotropic EightOdd
open scoped Classical BigOperators
set_option maxHeartbeats 1800000

def labelOf (x:Word 2):Fin 4:=labelBit (x 0) (x 1)

theorem labelOf_injective:Function.Injective labelOf:=by decide

def parityAt (labels:Fin 9→Word 2) (x:Word 9) (i:Fin 4):F:=
  ∑ j:Fin 9,if labelOf (labels j)=i then x j else 0

theorem block_parities (labels:Fin 9→Word 2) (x:Word 9):
    ((∑ j:Fin 9,x j)=0 ∧ (∑ j:Fin 9,x j • labels j)=0) ↔
    (∀ a b:Fin 4,parityAt labels x a=parityAt labels x b) := by
  let P:=parityAt labels x
  have s:(∑ j:Fin 9,x j)=P 0+P 1+P 2+P 3:=by
    unfold P parityAt
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (by decide : ∀ (v:Fin 4) (e:F),
      e=(if v=0 then e else 0)+(if v=1 then e else 0)+(if v=2 then e else 0)+(if v=3 then e else 0)) _ _
  have t (k:Fin 2):((∑ j:Fin 9,x j • labels j):Word 2) k=
      P (if k=0 then 1 else 2)+P 3:=by
    unfold P parityAt
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (by decide : ∀ (u:Word 2) (k:Fin 2) (e:F),
      e*u k=(if labelOf u=(if k=0 then 1 else 2) then e else 0)+(if labelOf u=3 then e else 0)) _ k _
  have z:((∑ j:Fin 9,x j • labels j):Word 2)=0 ↔ P 1+P 3=0 ∧ P 2+P 3=0:=by
    constructor
    · intro e
      have z0:((∑ j:Fin 9,x j • labels j):Word 2) 0=0:=congrFun e 0
      have z1:((∑ j:Fin 9,x j • labels j):Word 2) 1=0:=congrFun e 1
      rw [t] at z0 z1
      exact ⟨z0,z1⟩
    · rintro ⟨q0,q1⟩
      funext i
      change ((∑ j:Fin 9,x j • labels j):Word 2) i=0
      rw [t]
      fin_cases i <;> first | exact q0 | exact q1
  rw [s,z]
  have test:∀ v:Fin 4→F,
      v 0+v 1+v 2+v 3=0 ∧ v 1+v 3=0 ∧ v 2+v 3=0 ↔
        ∀ i j:Fin 4,v i=v j:=by decide +kernel
  exact test P

theorem two_label_min {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=9)
    (hr:Module.finrank F (radical C)=2) (hf:full C) (hi:Function.Injective (column C))
    (P:Word 9→ₗ[F] F×Word 2) (labels:Fin 9→Word 2)
    (sur:Function.Surjective P) (ker:P.ker=(D.siteEval m).range)
    (law:∀ x,P x=((∑ j,x j),(∑ j,x j • labels j))) (a b:Fin 4) (ab:a≠b):
    3≤(Finset.univ.filter (fun j=>labelOf (labels j)=a)).card+
      (Finset.univ.filter (fun j=>labelOf (labels j)=b)).card := by
  have t:∀ a b:Fin 4,a≠b→∃ (d:Word 2) (e:F),d≠0 ∧
      ∀ v:Word 2,(e+dot v d=1↔labelOf v=a ∨ labelOf v=b):=by decide +kernel
  obtain ⟨d,e,d0,h⟩:=t a b ab
  let u (i:Fin 9):F:=e+dot (labels i) d
  have sum (x:Word 9):dot x u=e*(P x).1+dot (P x).2 d:=by
    rw [law]
    have s:(∑ i:Fin 2,(∑ j:Fin 9,x j • labels j) i*d i)=
        ∑ j:Fin 9,x j*(∑ i:Fin 2,labels j i*d i):=by
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
    have r:dot (∑ j:Fin 9,x j • labels j) d=∑ j:Fin 9,x j*dot (labels j) d:=s
    rw [r,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold u dot
    ring
  have un:u≠0:=by
    intro z
    obtain ⟨v,v1⟩:∃ v:Word 2,dot v d=1:=(by decide : ∀ d:Word 2,d≠0→∃ v:Word 2,dot v d=1) d d0
    obtain ⟨x,hx⟩:=sur (0,v)
    have bad:=sum x
    rw [z,show dot x (0:Word 9)=0 by simp [dot],hx,mul_zero,zero_add,v1] at bad
    exact zero_ne_one bad
  have orth (x:Word 6):dot (D.siteEval m x) u=0:=by
    rw [sum,show P (D.siteEval m x)=0 from LinearMap.mem_ker.mp (ker.symm ▸ ⟨x,rfl⟩)]
    simp [dot]
  have low:=D.site_check_min3 m hr hf hi u un orth
  have z (j:Fin 9):u j≠0 ↔ labelOf (labels j)=a ∨ labelOf (labels j)=b :=
    ((by decide : ∀ t:F,t≠0↔t=1) _).trans (h _)
  unfold wt hammingNorm at low
  simp only [z] at low
  rw [←Finset.filter_union_right] at low
  have dis:Disjoint (Finset.univ.filter (fun j=>labelOf (labels j)=a))
      (Finset.univ.filter (fun j=>labelOf (labels j)=b)):=by
    refine Finset.disjoint_left.mpr (fun j ha hb=>ab ?_)
    exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
  rw [Finset.card_union_of_disjoint dis] at low
  exact low

end Binary57.NineZero

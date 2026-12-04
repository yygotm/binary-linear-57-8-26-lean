import Binary57.SixAuxBlocks
import Binary57.OddBlockGeometry
namespace Binary57.Chart.ExcessEvaluation
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1850000

def firstThree : Word 6:=fun i=>if i.val<3 then 1 else 0

def block33 : (Word 2×Word 2)→ₗ[F] Word 6 where
  toFun u:=![u.1 0,u.1 1,u.1 0+u.1 1,u.2 0,u.2 1,u.2 0+u.2 1]
  map_add' u v:=by funext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' a u:=by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

def block33First (y:Word 6):Word 2:=![y 0,y 1]
def block33Second (y:Word 6):Word 2:=![y 3,y 4]

theorem block33_inj:Function.Injective block33:=by
  intro u v h
  apply Prod.ext <;> funext i <;> fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 3
  · exact congrFun h 4

theorem block33_range (y:Word 6):y∈block33.range ↔ dot y firstThree=0 ∧ dot y (firstThree+1)=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (by decide +kernel : ∀ u:Word 2×Word 2,dot (block33 u) firstThree=0 ∧
      dot (block33 u) (firstThree+1)=0) u
  · intro h
    exact ⟨(block33First y,block33Second y),
      (by decide +kernel : ∀ y:Word 6,dot y firstThree=0 ∧ dot y (firstThree+1)=0→
        block33 (block33First y,block33Second y)=y) y h⟩

theorem block33_weight : ∀ p:Word 2×Word 2,wt (block33 p)=
    (if p.1=0 then 0 else 2)+(if p.2=0 then 0 else 2) := by decide +kernel

theorem coordinate_permute_dot {n:ℕ} (p:Equiv.Perm (Fin n)) (x y:Word n):
    dot (Binary57.Cost.permute p x) (Binary57.Cost.permute p y)=dot x y :=
  Equiv.sum_comp p (fun i=>x i*y i)

theorem coordinate_permute_wt {n:ℕ} (p:Equiv.Perm (Fin n)) (x:Word n):
    wt (Binary57.Cost.permute p x)=wt x := by
  simp only [wt,norm_eq_sum]
  exact Equiv.sum_comp p (fun i=>(x i).val)

theorem equal_weight_permutation {n:ℕ} (u v:Word n) (e:wt u=wt v) :
    ∃ p:Equiv.Perm (Fin n),Binary57.Cost.permute p u=v := by
  have eqCount (t:F):((Finset.univ:Finset (Fin n)).filter (fun i=>v i=t)).card=
      ((Finset.univ:Finset (Fin n)).filter (fun i=>u i=t)).card := by
    have h (x:Word n):((Finset.univ:Finset (Fin n)).filter (fun i=>x i=1)).card=wt x:=by
      unfold wt hammingNorm
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (by decide : ∀ b:F,b=1↔b≠0) _
    rcases Binary60.Low.bitCases t with z|o
    · rw [z]
      have b (x:Word n):((Finset.univ:Finset (Fin n)).filter (fun i=>x i=0)).card+wt x=n:=by
        simpa only [wt,hammingNorm,Finset.card_univ,Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin n))) (fun i=>x i=0)
      have x:=b u
      have y:=b v
      omega
    · rw [o,h,h,e]
  obtain ⟨p,h⟩:=Binary57.Cost.match_labels v u eqCount
  exact ⟨p,funext h⟩

variable {C:BinaryCode 57} {D:Chart C 6 2} (T:ExcessEvaluation D 6)

theorem block33_chart (hr:Module.finrank F (radical C)=2)
    (rank:Module.finrank F T.eval.range=4) (ev:∀ x,2∣wt (T.eval x)):
    ∃ (P:Word 6→ₗ[F] (Word 2×Word 2)) (e:Equiv.Perm (Fin 6)),
      Function.Surjective P ∧ P.ker=T.eval.ker ∧
      ∀ x,Binary57.Cost.permute e (T.eval x)=block33 (P x) := by
  obtain ⟨a,w,range⟩:=T.two_block_image hr rank ev
  obtain ⟨e,ae⟩:=equal_weight_permutation a firstThree (w.trans (by decide : 3=wt firstThree))
  let E:=Binary57.Cost.permute e
  let L:=E.toLinearMap.comp T.eval
  have lrange:L.range=block33.range:=by
    ext x
    obtain ⟨y,rfl⟩:=E.surjective x
    have left:E y∈L.range↔y∈T.eval.range:=by
      constructor
      · rintro ⟨x,h⟩
        exact ⟨x,E.injective h⟩
      · rintro ⟨x,rfl⟩
        exact ⟨x,rfl⟩
    have right:E y∈block33.range↔y∈T.eval.range:=by
      rw [range,LinearMap.mem_ker,checksOf,block33_range]
      change dot (E y) firstThree=0 ∧ dot (E y) (firstThree+1)=0 ↔ (dot y a,dot y (a+1))=(0,0)
      have one:E 1=1:=by funext i; rfl
      rw [←ae,←one,←map_add,coordinate_permute_dot,coordinate_permute_dot,Prod.mk.injEq,one]
    exact left.trans right.symm
  let B:=LinearEquiv.ofInjective block33 block33_inj
  let Q:=LinearEquiv.ofEq L.range block33.range lrange
  let L0:=L.codRestrict L.range (fun x=>⟨x,rfl⟩)
  let P:=B.symm.toLinearMap.comp (Q.toLinearMap.comp L0)
  have evP (x:Word 6):block33 (P x)=E (T.eval x):=by
    change (B (B.symm (Q (L0 x)))).val=_
    rw [B.apply_symm_apply]
    rfl
  have sur:Function.Surjective P:=by
    intro u
    obtain ⟨x,e⟩:block33 u∈L.range:=lrange.symm ▸ ⟨u,rfl⟩
    exact ⟨x,block33_inj ((evP x).trans e)⟩
  have eq:P.ker=T.eval.ker:=by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      have e:=evP x
      rw [h,map_zero,←E.map_zero] at e
      exact E.injective e.symm
    · intro h
      apply block33_inj
      rw [evP,h,map_zero,map_zero]
  exact ⟨P,e,sur,eq,fun x=>(evP x).symm⟩

end Binary57.Chart.ExcessEvaluation

import Binary57.EightBlockCheck
import Binary57.ThirteenFortyEmbedding
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {C:BinaryCode 57} (D:Chart C 6 2)

 

theorem full_eight_off (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (T:Word 6→ₗ[F] Word 8) (even:∀ x,2∣wt (T x)) (L:Submodule F (Word 6))
    (par:∀ x,halfBit (T x)=D.qBase x+(if x∈L then 0 else 1))
    (a:Word 6) (w:T a=fullEight) : a∉L ∧ D.qBase a=1 := by
  let E:=T.range
  have evenE (x:E):2∣wt x.val:=by obtain ⟨u,e⟩:=x.property; rw [←e]; exact even u
  have a0:a≠0:=by
    intro z
    rw [z,map_zero] at w
    exact (by decide : (0:Word 8)≠fullEight) w
  have no:a∉L:=by
    intro inL
    have inv (y:Word 6):(if y+a∈L then (0:F) else 1)=(if y∈L then 0 else 1):=by
      have e:y+a∈L↔y∈L:=by
        constructor
        · intro i
          have t:=L.sub_mem i inL
          rwa [add_sub_cancel_right] at t
        · intro i
          exact L.add_mem i inL
      exact if_congr e rfl rfl
    have bit0:D.qBase a=0:=by
      have z:=par a
      rw [if_pos inL,add_zero,w,show halfBit fullEight=0 by decide] at z
      exact z.symm
    have r (y:Word 6):halfBit (T (y+a))=halfBit (T y):=by
      let u:E:=⟨T y,⟨y,rfl⟩⟩
      let v:E:=⟨T a,⟨a,rfl⟩⟩
      have p:=halfBit_add evenE u v
      change halfBit (T y+T a)=halfBit (T y)+halfBit (T a)+dot (T y) (T a) at p
      rw [w,show halfBit fullEight=0 by decide,dot_comm (T y),eight_parity,
        (ZMod.natCast_eq_zero_iff _ 2).mpr (even y),add_zero,add_zero] at p
      rwa [map_add,w]
    have B:D.quotientPair a=0:=by
      apply LinearMap.ext
      intro y
      have t:=r y
      rw [par,par,inv,D.base_add ev,bit0,add_zero] at t
      change D.quotientPair a y=0
      have h : D.qBase y + D.quotientPair a y + (if y∈L then (0:F) else 1) =
          D.qBase y+(if y∈L then 0 else 1):=t
      exact add_eq_left.mp (add_right_cancel h)
    exact a0 (D.quotientPair_inj hr (B.trans (map_zero _).symm))
  have v:=par a
  rw [w,show halfBit fullEight=0 by decide,if_neg no] at v
  exact ⟨no,(by decide : ∀ b:F,0=b+1→b=1) _ v⟩

theorem eight_full_exists (T:ExcessEvaluation D 8) (a:Word 8) (ha:wt a=4)
    (rang:∀ x:Word 8,x∈T.eval.range ↔ dot a x=0 ∧ dot fullEight x=0) :
    ∃ x:Word 6,T.eval x=fullEight := by
  apply (rang fullEight).mpr
  rw [dot_comm a,eight_parity,ha]
  decide

theorem thirteen_forty_odd_blocks (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=13) (zero:D.markSum=0) (w:mass (D.auxG 6)=40) :
    ∃ (T:ExcessEvaluation D 8) (a:Word 8),wt a=3 ∧
      (∀ x:Word 8,x∈T.eval.range ↔ dot a x=0 ∧ dot fullEight x=0) := by
  obtain ⟨T,L,Q,dim,dq,q0,g,inj,even,j,i,o,par⟩:= D.thirteen_forty_embedding hk hd ev hf hi br hr empty m zero w
  obtain ⟨a,size,range⟩:=D.eight_blocks T hr inj even
  refine ⟨T,a,size.resolve_right (fun ha=>?_),range⟩
  obtain ⟨x,hx⟩:=D.eight_full_exists T a ha range
  have p (x:Word 6):halfBit (T.eval x)=D.qBase x+(if x∈L then 0 else 1):=par x
  obtain ⟨out,q⟩:=D.full_eight_off ev hr T.eval even L p x hx
  have bad:=o x out
  rw [hx,show wt fullEight=8 by decide,q,ZMod.val_one,
    D.mark_singular hk ev br hi hr empty x q] at bad
  omega

end Binary57.Chart

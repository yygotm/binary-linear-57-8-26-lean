import Binary57.SelectedPeriod
import Binary57.SelectedWalsh
import Binary57.CostResidual
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped Classical BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def hyper {n} (C : BinaryCode n) (p : Fin n) := (lincol C p).ker.map C.subtype

theorem hyper_member {n} {C : BinaryCode n} {p : Fin n} {x : Word n} :
    x∈hyper C p ↔ x∈C ∧ x p=0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩
  · rintro ⟨hx,hp⟩; exact ⟨⟨x,hx⟩,hp,rfl⟩

theorem hyper_dim {C : BinaryCode 57} (hk : rank C=8) (hf : full C) (p : Fin 57) :
    rank (hyper C p)=7 := by
  let f := lincol C p
  have nz : f≠0 := by intro e; apply hf p; ext x; exact DFunLike.congr_fun e x
  have k := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have e := (Submodule.equivMapOfInjective C.subtype C.subtype_injective f.ker).finrank_eq
  change Module.finrank F f.ker=rank (hyper C p) at e
  change Module.finrank F C=8 at hk; omega

theorem hyper_active {n} {C : BinaryCode n} (hf : full C) (hi : Function.Injective (column C)) (p : Fin n) :
    active (hyper C p)=Finset.univ.erase p := by
  ext i; simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
  constructor
  · rintro ⟨x,hx⟩ rfl; exact hx (hyper_member.mp x.property).2
  · intro ne
    by_contra! no
    have vanish (x:C) (z : x.val p=0) : x.val i=0 := no ⟨x.val,hyper_member.mpr ⟨x.property,z⟩⟩
    obtain ⟨a,ap⟩ : ∃ a:C,a.val p≠0 := by
      by_contra! all; exact hf p (AddMonoidHom.ext all)
    have ai : a.val i≠0 := by
      intro az; apply hf i; apply AddMonoidHom.ext; intro x
      by_cases z : x.val p=0
      · exact vanish x z
      · have v := vanish (x+a) (by change x.val p+a.val p=0; rw [(Binary60.Low.bitCases _).resolve_left z,(Binary60.Low.bitCases _).resolve_left ap]; decide)
        change x.val i+a.val i=0 at v; change x.val i=0; simpa [az] using v
    apply ne; apply hi; apply AddMonoidHom.ext; intro x
    by_cases z : x.val p=0
    · exact (vanish x z).trans z.symm
    · have b := (Binary60.Low.bitCases _).resolve_left z
      have v := vanish (x+a) (by change x.val p+a.val p=0; rw [b,(Binary60.Low.bitCases _).resolve_left ap]; decide)
      change x.val i+a.val i=0 at v; rw [(Binary60.Low.bitCases _).resolve_left ai] at v
      change x.val i=x.val p
      rw [b]; exact (by decide : ∀ u:F,u+1=0 → u=1) _ v

theorem effective_puncture_eq {n} {C : BinaryCode n} (c : C) :
    effective (puncture c.val C).range + wt c.val=effective C := by
  simp only [effective,wt,norm_eq_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases z : c.val i=0
  · have eq : (∃ y : (puncture c.val C).range, y.val i≠0) ↔ ∃ x:C,x.val i≠0 := by
      constructor
      · rintro ⟨⟨_,x,rfl⟩,h⟩; exact ⟨x,by simpa [puncture,z] using h⟩
      · rintro ⟨x,h⟩; exact ⟨⟨_,x,rfl⟩,by simpa [puncture,z] using h⟩
    simp only [z,ZMod.val_zero,add_zero]
    split_ifs with a b b
    · rfl
    · exact (b (eq.mp a)).elim
    · exact (a (eq.mpr b)).elim
    · rfl
  · have off : ¬∃ y : (puncture c.val C).range,y.val i≠0 := by
      rintro ⟨⟨_,x,rfl⟩,h⟩; simp [puncture,z] at h
    rw [if_neg off,if_pos (show ∃ x:C,x.val i≠0 from ⟨c,z⟩),(Binary60.Low.bitCases _).resolve_left z]; decide

theorem selected_shortening {C : BinaryCode 57} (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (p : Fin 57) (c : C) (represents : ∀ x:C,dot x.val c.val=x.val p)
    (ns : halfBit c.val=1) (top : wt c.val≤44) :
    (wt c.val=26 ∧ ∃ t : hyper C p,t.val=c.val ∧
      rank (puncture t.val (hyper C p)).range=6 ∧ effective (puncture t.val (hyper C p)).range=30 ∧
      HasMinDistanceAtLeast (puncture t.val (hyper C p)).range 14 ∧
      ∀ y : (puncture t.val (hyper C p)).range,2∣wt y.val) ∨
    ((wt c.val=30 ∨ wt c.val=38) ∧ ∀ x:C,x.val p=0 → heightParity (x+c).val=heightParity x.val) := by
  let K := hyper C p
  have eff : effective K=56 := by rw [←active_card,hyper_active hf hi,Finset.card_erase_of_mem (Finset.mem_univ p)]; decide
  have kd : HasMinDistanceAtLeast K 26 := fun x hx => hd x (hyper_member.mp hx).1
  have ke (x:K) : 2∣wt x.val := ev ⟨_,(hyper_member.mp x.property).1⟩
  have cp : c.val p=0 := by
    rw [←represents c]; unfold dot; rw [←overlap_mod]; have e := ev c
    have eq : overlap c.val c.val=wt c.val := by
      unfold overlap; rw [wt,norm_eq_sum]; exact Finset.sum_congr rfl (fun i _ => (by decide : ∀ b:F,(b*b).val=b.val) _)
    rw [eq]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr e
  let t : K := ⟨c.val,hyper_member.mpr ⟨c.property,cp⟩⟩
  have rt : t∈radical K := fun x => (represents ⟨_,(hyper_member.mp x.property).1⟩).trans (hyper_member.mp x.property).2
  have dim := hyper_dim hk hf p
  rcases short_nonsingular_good dim kd ke eff.le t rt ns top with h|⟨w,per⟩
  · left
    obtain ⟨k,_,d,par⟩ := even_short_residual (lo:=14) dim kd ke eff.le rt h (by decide) (by decide) (by omega)
    have e := effective_puncture_eq t; rw [eff,h] at e
    exact ⟨h,t,rfl,k,(show effective (puncture t.val K).range=30 by omega),d,par⟩
  · right; exact ⟨w,fun x hx => per ⟨x.val,hyper_member.mpr ⟨x.property,hx⟩⟩⟩
end Binary57.Marks

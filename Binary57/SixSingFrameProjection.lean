import Binary57.SixSingHighCount
import Binary57.EvenFourCycle
namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic ExcessEvaluation EvenFourCycle
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2490000

def evenFourEmbed : Word 4→ₗ[F] Word 6 where
  toFun x:=![0,0,x 0,x 1,x 2,x 3]
  map_add' :=by decide +kernel
  map_smul' :=by decide +kernel

def projection4 : Word 6→ₗ[F] Word 4 where
  toFun x:=![x 2+x 0,x 3+x 0,x 4+x 0,x 5+x 0]
  map_add' x y:=by funext i; fin_cases i <;> simp [Pi.add_apply] <;> abel
  map_smul' a x:=by funext i; fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

theorem quotient_law :
    ∀ x:Word 6,x∈evenCuts→evenFourEmbed (projection4 x)+x 0 • (1:Word 6)=x ∧
      2∣wt (projection4 x) :=by decide +kernel

private theorem projection0 :
    ∀ x:Word 6,x∈evenCuts→projection4 x=0→x=0∨x=1 :=by decide +kernel

private theorem high_parity : ∀ x:Word 6,x∈evenCuts→x≠0→x≠1→
    (if 4≤wt x then (1:F) else 0)=x 0+(if projection4 x=1 then 1 else 0):=by decide +kernel

variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 6} (H:SixSingRankFive D T)

theorem form_frame (ev:∀ x:C,2∣wt x.val) (par:∀ x,2∣wt (T.eval x))
    (full:(1:Word 6)∈H.Fm) (fours:(H.Fm.filter (fun x=>4≤wt x)).card=2∨
      (H.Fm.filter (fun x=>4≤wt x)).card=4) :
    let S:=H.Fm.erase 1
    ∃ e:Word 6,e∈S ∧
      (∃ p:Equiv.Perm (Fin 4),crossing.image (rename4 p)=S.image projection4 ∧
        rename4 p (edge4 0 2)=projection4 e) ∧
      ∀ x∈S,x 0=(if (H.Fm.filter (fun x=>4≤wt x)).card=2 then
        (if x=e then 1 else 0) else (if x=e then 0 else 1)) :=by
  let S:=H.Fm.erase 1
  let U:=S.image projection4
  have sc:S.card=4:=by rw [Finset.card_erase_of_mem full,H.frame_card]
  have sm (x:Word 6) (hx:x∈S):x∈evenCuts ∧ x≠0 ∧ x≠1:=by
    obtain ⟨h,m⟩:=Finset.mem_erase.mp hx
    exact ⟨H.frame_cuts ev par _ m,fun z=>H.frame_no0 (z ▸ m),h⟩
  have sum:∑ x∈S,x=(1:Word 6):=by
    have s:=Finset.sum_erase_add (s:=H.Fm) (fun x:Word 6=>x) full
    change (∑ x∈S,x)+1=∑ x∈H.Fm,x at s
    rw [H.frame_sum] at s
    exact (by decide +kernel : ∀ a:Word 6,a+1=0→a=1) _ s
  have proj_inj:Set.InjOn (projection4:Word 6→Word 4) S:=by
    intro x hx y hy e
    have sz:x+y∈evenCuts:=evenCuts.add_mem (sm x hx).1 (sm y hy).1
    have ez:projection4 (x+y)=0:=by
      rw [map_add,e]
      exact (by decide : ∀ y:Word 4,y+y=0) _
    rcases projection0 _ sz ez with t|t
    · exact (by decide +kernel : ∀ a b:Word 6,a+b=0→a=b) x y t
    · by_contra n
      exact H.frame_avoids x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 n (t.symm ▸ full)
  have highS: (S.filter (fun x=>4≤wt x)).card+1=(H.Fm.filter (fun x=>4≤wt x)).card:=by
    change ((H.Fm.erase 1).filter (fun x=>4≤wt x)).card+1=_
    rw [Finset.filter_erase,Finset.card_erase_add_one]
    exact Finset.mem_filter.mpr ⟨full,by decide⟩
  have parr:((S.filter (fun x=>4≤wt x)).card:F)=1:=by
    rcases fours with e|e
    · rw [show (S.filter (fun x=>4≤wt x)).card=1 by omega]; rfl
    · rw [show (S.filter (fun x=>4≤wt x)).card=3 by omega]; decide
  have highSum:(∑ x∈S,if 4≤wt x then (1:F) else 0)=1:=by
    conv_rhs => rw [←parr,Finset.card_filter,Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have p0:(∑ x∈S,x 0)=1:=by
    have h:=congrArg (fun w:Word 6=>w 0) sum
    change (∑ x∈S,x) (0:Fin 6)=(1:Word 6) (0:Fin 6) at h
    rw [Finset.sum_apply] at h
    exact h
  have nofull (x:Word 6) (hx:x∈S):projection4 x≠1:=by
    have a:=Finset.sum_congr (s₁:=S) rfl (fun x hx=>high_parity x (sm x hx).1 (sm x hx).2.1 (sm x hx).2.2)
    rw [Finset.sum_add_distrib,p0,highSum] at a
    have z:(∑ x∈S,if projection4 x=1 then (1:F) else 0)=0:=
      add_left_cancel (a.symm.trans (add_zero _).symm)
    have o:(∑ x∈S,if projection4 x=1 then (1:F) else 0)=
        ∑ y∈U,if y=1 then (1:F) else 0:=by
      unfold U
      rw [Finset.sum_image proj_inj]
    rw [o,Finset.sum_ite_eq'] at z
    intro q
    have u:(1:Word 4)∈U:=Finset.mem_image.mpr ⟨x,hx,q⟩
    rw [if_pos u] at z
    exact one_ne_zero z
  have w2 (x:Word 4) (hx:x∈U):wt x=2:=by
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    have r:=sm y hy
    have even:2∣wt (projection4 y):=(quotient_law y r.1).2
    have up:wt (projection4 y)≤4:=(Finset.card_filter_le _ _).trans (by decide)
    have nz:wt (projection4 y)≠0:=fun x=>((projection0 _ r.1 (hammingNorm_eq_zero.mp x)).elim r.2.1 r.2.2)
    have pf : ∀ x:Word 4,wt x=4→x=1:=by decide
    have no:wt (projection4 y)≠4:=fun x=>nofull y hy (pf _ x)
    omega
  have us:∑ x∈U,x=0:=by
    unfold U
    rw [Finset.sum_image proj_inj,←map_sum,sum]
    decide
  have uk:U.card=4:=(Finset.card_image_of_injOn proj_inj).trans sc
  have bitLaw (x:Word 6) (hx:x∈S):x 0=(if 4≤wt x then (1:F) else 0):=by
    have a:=high_parity x (sm x hx).1 (sm x hx).2.1 (sm x hx).2.2
    rw [if_neg (nofull x hx),add_zero] at a
    exact a.symm
  rcases fours with lo|hi
  · have sz:(S.filter (fun x=>4≤wt x)).card=1:=by omega
    obtain ⟨e,ea⟩:=Finset.card_eq_one.mp sz
    have he:e∈S:=(Finset.mem_filter.mp (ea.symm ▸ Finset.mem_singleton_self e)).1
    refine ⟨e,he,cycle_normal U uk us w2 _ (Finset.mem_image.mpr ⟨e,he,rfl⟩),fun x hx=>?_⟩
    have eq:4≤wt x↔x=e:=by
      rw [←Finset.mem_singleton (a:=e) (b:=x)]
      rw [←ea,Finset.mem_filter]
      exact ⟨fun a=>⟨hx,a⟩,And.right⟩
    rw [lo,if_pos rfl,bitLaw x hx,if_congr eq rfl rfl]
  · have e: (S.filter (fun x=>¬4≤wt x)).card=1:=by
      have a:=Finset.card_filter_add_card_filter_not (s:=S) (p:=fun x=>4≤wt x)
      omega
    obtain ⟨e,ea⟩:=Finset.card_eq_one.mp e
    have he:e∈S:=(Finset.mem_filter.mp (ea.symm ▸ Finset.mem_singleton_self e)).1
    refine ⟨e,he,cycle_normal U uk us w2 _ (Finset.mem_image.mpr ⟨e,he,rfl⟩),fun x hx=>?_⟩
    have eq:¬4≤wt x↔x=e:=by
      rw [←Finset.mem_singleton (a:=e) (b:=x)]
      rw [←ea,Finset.mem_filter]
      exact ⟨fun a=>⟨hx,a⟩,And.right⟩
    rw [hi,if_neg (by decide),bitLaw x hx]
    by_cases q:x=e
    · rw [if_pos q,if_neg (eq.mpr q)]
    · rw [if_neg q,if_pos (not_not.mp (mt eq.mp q))]

end Binary57.Chart.SixSingRankFive

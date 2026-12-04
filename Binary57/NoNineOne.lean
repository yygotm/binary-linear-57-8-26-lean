import Binary57.NineOneSpectrumFromCode
import Binary57.NineOneModeClose
import Binary57.NineOneRankProfile
import Binary57.NineOneEight
import Binary57.LargeCap42
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks NineOneAggregate OneProjection
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem exclude_profile (M:OneProjection D) (S:OutsideChart M)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (six:D.aConst M.G.z=6) (cap:∀ x:C,wt x.val≤42)
    (b11:11≤Binary60.lines C Finset.univ)
    (isZero:Bool) (f:ℕ→List ℕ)
    (T:addProfile S.t S.alpha.val S.d isZero f∈types S.t)
    (well:∀ u:Fin 16,oddTotal (S.h u)∈f u.val ∧ (isZero=true→ oddTotal (S.h u)%4=0))
    (period:(addProfile S.t S.alpha.val S.d isZero f).1=true→
      CodeArithmetic.mass (fun x:C=>heightParity x.val)≤32) : False := by
  let A:=addProfile S.t S.alpha.val S.d isZero f
  have d:A.2.1=S.d:=rfl
  obtain ⟨h,b⟩:=M.spectrum_data S hk hd ev hf hi br hr m six cap b11 A.1 period
  have ok:distribution A.1 A.2.1 (spectrumCount C 8).toNat S.outsideTotals=some (spectrumList C):=by
    rw [d]; exact b
  have mem:=spectra_subset S.t A T S.outsideTotals _ h (S.actual_pick isZero f well) _ ok
  exact M.no_nine_spectrum S hk hd ev hf hi br hr m six cap mem

 

theorem no_nine_one (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=9) (one:(nonsing C).card=1)
    (top:∀ x:C,wt x.val≤44) (b11:11≤Binary60.lines C Finset.univ) : False := by
  obtain ⟨G,E,i,j,q,b⟩:=D.nine_one_plane hk hd ev hf hi br hr m top one
  let M:OneProjection D:=⟨G,E,i,j,q,b⟩
  have choices: D.aConst G.z=6 ∨ D.aConst G.z=8:=(G.a_cases (Or.inr m)).2 m
  rcases choices with six|eight
  · have cap:=D.nine_cap42 hk hd ev hf hi br hr m top
    obtain ⟨S⟩:=makeOutsideChart M hk hd ev hf hi br hr m six top
    obtain ⟨c,l,a,b,p,k,s,dl,da,db,formula⟩:=M.outside_fibre_form ev hr
    have rule := exclude_profile D M S hk hd ev hf hi br hr m six cap b11
    by_cases no:p=0 ∧ k=0 ∧ s=0
    · obtain ⟨rfl,rfl,rfl⟩:=no
      obtain ⟨f,_,t,z⟩:=rank_zero_profile S c l a b dl da db formula
      exact rule true f t (fun u=>⟨(z u).1,fun _=>(z u).2⟩)
        (fun h=>(Bool.false_ne_true h).elim)
    · have ne:p≠0 ∨ k≠0 ∨ s≠0:=by tauto
      obtain ⟨f,t,z,which⟩:=rank_two_profile S c l a b p k s dl da db ne formula
      refine rule false f t (fun u=>⟨z u,fun h=>(Bool.false_ne_true h).elim⟩) (fun x=>?_ )
      obtain ⟨s0,eq⟩:=which x
      subst s
      exact M.outside_zero_derivative hk hd ev hf hi br hr m c l a b p k (by tauto) formula eq
  · exact M.eight_mark_impossible hk hd ev hf hi br hr m eight

end Binary57.Chart

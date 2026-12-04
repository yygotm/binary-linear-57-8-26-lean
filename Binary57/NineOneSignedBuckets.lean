import Binary57.NineOneSixFourier
import Binary57.NineOneOutsideParity
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

noncomputable def binSet (w:Word 4):Finset (Fin 57):=M.outsideMarks.filter (fun i=>(M.P i).2=w)
noncomputable def signedBin (w:Word 4):ℤ:=∑ i∈M.binSet w,sign (qPair (M.P i).1 (bits2 0 1))

theorem signed_bin_cases (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (hr:Module.finrank F (radical C)=2) (w:Word 4) :
    if M.bucket w=1 then |M.signedBin w|=1 else M.signedBin w=0 := by
  have c:M.bucket w≤2:=M.bin_at_most_two ev hf hi hr w
  rcases (show M.bucket w=0 ∨ M.bucket w=1 ∨ M.bucket w=2 by omega) with z|z|z
  · have f:M.binSet w=∅:=Finset.card_eq_zero.mp z
    simp [z,signedBin,f]
  · obtain ⟨i,s⟩:=Finset.card_eq_one.mp (show (M.binSet w).card=1 from z)
    rw [if_pos z,signedBin,s,Finset.sum_singleton]
    exact (by decide : ∀ a:F,|sign a|=1) _
  · rw [if_neg (by omega : M.bucket w≠1)]
    obtain ⟨i,j,n,eq⟩:=Finset.card_eq_two.mp (show (M.binSet w).card=2 from z)
    have memi:i∈M.binSet w:=by rw [eq]; simp
    have memj:j∈M.binSet w:=by rw [eq]; simp
    have vi:=Finset.mem_filter.mp memi
    have vj:=Finset.mem_filter.mp memj
    have two (k:Fin 57) (mk:k∈M.outsideMarks):qPair (M.P k).1 xy=1:=by
      obtain ⟨a,h⟩:=Finset.mem_filter.mp mk
      have t:=M.bill k a hr ev (xy,0)
      rw [M.image,h,show ∀ x:Word 4,wPair x 0=0 by decide,add_zero] at t
      exact t.symm
    have z':(M.P i).1≠(M.P j).1:=by
      intro d
      have mi:= (Finset.mem_filter.mp vi.1).1
      have mj:= (Finset.mem_filter.mp vj.1).1
      have eq:M.P i=M.P j:=Prod.ext d (vi.2.trans vj.2.symm)
      exact n (D.frequency_inj hi i j (Finset.mem_filter.mp ((marked_group D hr).symm ▸ mi)).2
        (Finset.mem_filter.mp ((marked_group D hr).symm ▸ mj)).2 (M.e.symm.injective eq))
    rw [signedBin,eq,Finset.sum_pair n]
    exact (by decide : ∀ a b:Word 2,a≠b→qPair a xy=1→qPair b xy=1→
      sign (qPair a (bits2 0 1))+sign (qPair b (bits2 0 1))=0) _ _ z' (two i vi.1) (two j vj.1)

theorem outside_gap_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=9) (y:Word 4) :
    D.layerMass (M.e (bits2 0 1,y))-D.layerMass (M.e (bits2 1 1,y))=
    -transform4 M.signedBin y := by
  let A:=M.e (bits2 0 1,y)
  let B:=M.e (bits2 1 1,y)
  have ab:A+M.G.z=B:=by
    rw [←M.image]
    change M.e (bits2 0 1,y)+M.e (xy,0)=M.e (bits2 1 1,y)
    rw [←map_add,Prod.mk_add_mk,add_zero,show bits2 0 1+xy=bits2 1 1 by decide]
  have v:=M.origin_plane_val hk ev br m (bits2 0 1) y
  have u:=M.origin_plane_val hk ev br m (bits2 1 1) y
  rw [show anis (bits2 0 1)=anis (bits2 1 1) by decide] at v
  change D.layerMass A=(D.aConst A:ℤ)-4+2*((anis (bits2 1 1)+hyp4 y).val:ℤ) at v
  change D.layerMass B=(D.aConst B:ℤ)-4+2*((anis (bits2 1 1)+hyp4 y).val:ℤ) at u
  have row (i:Fin 57):((D.phase i A).val:ℤ)-(D.phase i B).val =
      if D.phase i M.G.z=1 then -sign (D.phase i A) else 0 := by
    rw [←ab,map_add]
    exact (by decide : ∀ a b:F,((a.val:ℤ)-(a+b).val)=if b=1 then -sign a else 0) _ _
  have g:=Finset.sum_congr (s₁:=D.group 0) rfl (fun i _=>row i)
  simp only [Finset.sum_sub_distrib,←Nat.cast_sum,←Finset.sum_filter,Finset.sum_neg_distrib] at g
  change ((D.aConst A:ℤ)-(D.aConst B:ℤ))= -(∑ i∈M.outsideMarks,sign (D.phase i A)) at g
  unfold transform4 signedBin binSet
  simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  have e (i:Fin 57) (h:i∈M.outsideMarks):
      (∑ w:Word 4, if (M.P i).2=w then sign (qPair (M.P i).1 (bits2 0 1))*sign (wPair w y) else 0)=
      sign (D.phase i A) := by
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [←sign_add,M.bill i (Finset.mem_filter.mp h).1 hr ev]
  rw [Finset.sum_congr rfl e,←g]
  change D.layerMass A-D.layerMass B=_
  omega

theorem signed_support (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (hr:Module.finrank F (radical C)=2) (six:M.outsideMarks.card=6) :
    let S:=Finset.univ.filter (fun w=>M.bucket w=1)
    let d:=(Finset.univ.filter (fun w=>M.bucket w=2)).card
    S.card+2*d=6 ∧ ∀ w,M.signedBin w=if w∈S then M.signedBin w else 0 := by
  dsimp only
  have a:=(count_bins4 M.bucket (M.bin_at_most_two ev hf hi hr)).1
  rw [M.bin_total,six] at a
  refine ⟨by omega,fun w=>?_⟩
  by_cases b:M.bucket w=1
  · simp [b]
  · have f:=M.signed_bin_cases ev hf hi hr w
    simp only [b,ite_false] at f
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,b,ite_false] using f

end Binary57.Chart.OneProjection

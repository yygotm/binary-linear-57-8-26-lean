import Binary57.PlaneCharacter
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def qzeros:=Finset.univ.filter (fun x:Word 6=>D.qBase x=0)
noncomputable def orthoCut (s:Finset (Word 6)) (a:Word 6):=s.filter (fun x=>D.quotientPair a x=0)
noncomputable def sectionZeros (a d:Word 6):=D.orthoCut (D.orthoCut D.qzeros a) d
def sg (t:Word 6) : ℤ := (if t=0 then 64 else 0)-8*D.pq t

theorem qzeros_transform (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (t:Word 6) : 2*(∑ x∈D.qzeros,D.pk t x)=D.sg t := by
  have point (x:Word 6) : 2*(if D.qBase x=0 then D.pk t x else 0)=D.pk t x+D.pq x*D.pk t x := by
    exact (by decide : ∀ a b:F,2*(if a=0 then sign b else 0)=sign b+sign a*sign b) _ _
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>point x)
  rw [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_add_distrib,D.plane_orthogonal hr,D.plane_gauss hk ev (Or.inr ell)] at h
  unfold sg; rw [if_neg (by omega : delta C≠144)] at h
  change 2*(∑ x∈D.qzeros,D.pk t x)=_ at h; linarith

theorem ortho_transform (P:Finset (Word 6)) (a t:Word 6) :
    2*(∑ x∈D.orthoCut P a,D.pk t x)=(∑ x∈P,D.pk t x)+∑ x∈P,D.pk (t+a) x := by
  have point (x:Word 6) : 2*(if D.quotientPair a x=0 then D.pk t x else 0)=D.pk t x+D.pk (t+a) x := by
    simp only [pk,map_add,LinearMap.add_apply]
    exact (by decide : ∀ a b:F,2*(if b=0 then sign a else 0)=sign a+sign (a+b)) _ _
  have h:=Finset.sum_congr (s₁:=P) rfl (fun x _=>point x)
  rw [←Finset.mul_sum,←Finset.sum_filter,Finset.sum_add_distrib] at h; exact h

theorem secant_transform (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (a d t:Word 6) :
    8*(∑ x∈D.sectionZeros a d,D.pk t x)=D.sg t+D.sg (t+a)+D.sg (t+d)+D.sg (t+d+a) := by
  have h:=D.ortho_transform (D.orthoCut D.qzeros a) d t
  change 2*(∑ x∈D.sectionZeros a d,D.pk t x)=_ at h
  have g:=D.ortho_transform D.qzeros a t
  have j:=D.ortho_transform D.qzeros a (t+d)
  have c:=D.qzeros_transform hk ev hr ell
  linarith only [h,g,j,c t,c (t+a),c (t+d),c (t+d+a)]

theorem secant_size (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=2)
    (ell:delta C=112) (a d:Word 6) (qa:D.qBase a=0) (qd:D.qBase d=0) (ad:D.quotientPair a d=1) :
    (D.sectionZeros a d).card=6 := by
  have neA:a≠0:=by rintro rfl; simp at ad
  have neD:d≠0:=by rintro rfl; simp at ad
  have ne:d+a≠0:=by intro e; have eq: d=a:=(add_eq_zero_iff_eq _ _).mp e; subst d; have h: D.quotientPair a a=0:=Symplectic.alternating ev _; exact zero_ne_one (h.symm.trans ad)
  have q0:D.qBase 0=0:=by simp [qBase,halfBit]
  have qn:D.qBase (d+a)=1:=by rw [D.base_add ev,qd,qa,ad]; decide
  have h:=D.secant_transform hk ev hr ell a d 0
  simp [sg,pk,pq,zero_add,qa,qd,q0,neA,neD,ne,qn,sign] at h; omega
end Binary57.Chart

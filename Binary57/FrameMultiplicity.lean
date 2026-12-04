import Binary57.FrameCharacter
import Binary57.FrameAffine
import Binary57.TwoAtoms
namespace Binary57
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 4096
namespace Chart
variable {C : BinaryCode 57} (D : Chart C 4 4)

def freq (p : Fin 57) : Word 4 := fun i => D.restriction p (Pi.single i 1)

theorem restrict_freq (p : Fin 57) : D.restriction p=dotHom (D.freq p) := by
  apply AddMonoidHom.ext; intro x
  have rep : (∑ i,Pi.single i (x i))=x := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  have e := congrArg (D.restriction p) rep
  rw [map_sum] at e
  have bit (i : Fin 4) : D.restriction p (Pi.single i (x i))=x i*D.freq p i := by
    rcases (by decide : ∀ t:F,t=0 ∨ t=1) (x i) with a|a <;> simp [a,freq]
  simp_rw [bit] at e; exact e.symm

theorem group_freq (ξ : Word 4) : D.group (dotHom ξ)=Finset.univ.filter (fun p => D.freq p=ξ) := by
  ext p; simp only [group,Finset.mem_filter,Finset.mem_univ,true_and,D.restrict_freq]
  constructor
  · intro h; funext i
    have e := DFunLike.congr_fun h (Pi.single i 1)
    simpa [dotHom,dot,Pi.single_apply,ite_mul] using e
  · exact congrArg _

theorem group_total : ∑ ξ : Word 4,(D.group (dotHom ξ)).card=57 := by
  simp only [D.group_freq,Finset.card_filter]; rw [Finset.sum_comm]; simp

theorem root_weight_sum (u : Word 4) : wt (D.word 0 u).val=
    ∑ ξ : Word 4,(D.group (dotHom ξ)).card*(dot u ξ).val := by
  simp only [wt,norm_eq_sum,D.group_freq,Finset.card_filter,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq]
  apply Finset.sum_congr rfl; intro p _
  rw [D.eval,map_zero,zero_add,D.restrict_freq,if_pos (Finset.mem_univ _)]; rfl

noncomputable def liftSign (l : Word 4 →+ F) (z u : Word 4) : ℤ :=
  ∑ p∈D.group l,sign ((D.word z u).val p)

theorem liftSign_eq (l : Word 4 →+ F) (z u : Word 4) :
    D.liftSign l z u=D.signedGroup l z*sign (l u) := by
  simp only [liftSign,signedGroup,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun p hp => by rw [D.eval,(Finset.mem_filter.mp hp).2,sign_add])

theorem atom_sign (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    {a b z : Word 4} (rep : ∀ u,D.fibreH z u=atom a u+atom b u) (ξ : Word 4) (nz : ξ≠0) :
    2*D.liftSign (dotHom ξ) z a= -(1+sign (dot (a+b) ξ)) := by
  have tr := D.walsh_height hk ev ell z ξ nz
  have v : sign (dot ξ a)+sign (dot ξ b)= -2*D.signedGroup (dotHom ξ) z := by
    simpa [walsh,rep,atom,add_mul,Finset.sum_add_distrib,ite_mul] using tr
  rw [D.liftSign_eq,dot_add_left,sign_add,dot_comm a ξ,dot_comm b ξ]
  change 2*(D.signedGroup _ _*sign (dot a ξ))=_
  rw [dot_comm a ξ]
  have sq := (by decide : ∀ t : F,sign t*sign t=1) (dot ξ a)
  nlinarith [congrArg (fun i : ℤ => i*sign (dot ξ a)) v]

end Chart
namespace FiveFrame
variable {C : BinaryCode 57} {D : Chart C 4 4} (A : FiveFrame D)

theorem five_parity (v : Fin 5 → Word 4) (l : Word 4 →+ F) (p : Fin 57) (hp : p∈D.group l) :
    (∑ i : Fin 5,(D.word (A.pt i).val (v i)).val p)=l (∑ i,v i) := by
  simp_rw [D.eval,(Finset.mem_filter.mp hp).2,Finset.sum_add_distrib,←map_sum,A.points_sum,map_zero,zero_add]

theorem five_counts (v : Fin 5 → Word 4) (l : Word 4 →+ F) :
    4∣(5*((D.group l).card:ℤ)-(∑ i : Fin 5,D.liftSign l (A.pt i).val (v i))-
      2*(D.group l).card*(l (∑ i,v i)).val) := by
  let bits (p : Fin 57) : Word 5 := fun i => (D.word (A.pt i).val (v i)).val p
  have row (p : Fin 57) (hp : p∈D.group l) :
      (4:ℤ)∣(5-(∑ i : Fin 5,sign (bits p i))-2*(l (∑ i,v i)).val) := by
    have eq := A.five_parity v l p hp
    change (∑ i,bits p i)=_ at eq
    rw [←eq]
    exact (by decide : ∀ y : Word 5,(4:ℤ)∣5-(∑ i,sign (y i))-2*(∑ i,y i).val) _
  have sum := Finset.dvd_sum (s:=D.group l) row
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
  rw [Finset.sum_comm] at sum
  change _∣_*5-(∑ i,D.liftSign l (A.pt i).val (v i))-_ at sum
  convert sum using 1 <;> ring

theorem type_congruences (v : Fin 5 → Word 4) (dif : Word 4)
    (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+dif) u)
    (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (ξ : Word 4) (nz : ξ≠0) :
    let M := (D.group (dotHom ξ)).card
    (dot dif ξ=0 → M%4=if dot (∑ i,v i) ξ=0 then 3 else 1) ∧
    (dot dif ξ≠0 → 4∣M) := by
  have s (i : Fin 5) := D.atom_sign hk ev ell (rep i) ξ nz
  have cancel (i) : v i+(v i+dif)=dif := by ext j; exact (by decide : ∀ a b : F,a+(a+b)=b) _ _
  simp_rw [cancel] at s
  let M := (D.group (dotHom ξ)).card
  have cnt := A.five_counts v (dotHom ξ)
  change 4∣5*(M:ℤ)-_-2*M*(dot (∑ i,v i) ξ).val at cnt
  dsimp only
  constructor
  · intro hz
    have h (i : Fin 5) : D.liftSign (dotHom ξ) (A.pt i).val (v i)= -1 := by
      have g := s i; rw [hz] at g; norm_num [sign] at g; omega
    simp_rw [h] at cnt; norm_num1 at cnt
    change M%4=_; split_ifs with e
    · rw [e,show (0:F).val=0 by decide] at cnt; omega
    · have one := (by decide : ∀ a : F,a≠0 → a=1) _ e
      rw [one,show (1:F).val=1 by decide] at cnt; omega
  · intro hz
    have h (i : Fin 5) : D.liftSign (dotHom ξ) (A.pt i).val (v i)=0 := by
      have g := s i; simp [sign,hz] at g; omega
    simp_rw [h] at cnt; simp only [Finset.sum_const_zero,sub_zero] at cnt
    have par := D.sign_parity (dotHom ξ) (A.pt 0).val
    have z := D.liftSign_eq (dotHom ξ) (A.pt 0).val (v 0)
    rw [h] at z
    have non : sign (dotHom ξ (v 0))≠0 := by unfold sign; split <;> decide
    have zero := (mul_eq_zero.mp z.symm).resolve_right non
    rw [zero] at par
    change 2∣(0-(M:ℤ)) at par
    rcases (by decide : ∀ t : F,t.val=0 ∨ t.val=1) (dot (∑ i,v i) ξ) with e|e <;> rw [e] at cnt <;> omega

end FiveFrame
end Binary57

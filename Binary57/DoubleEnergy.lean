import Binary57.DoubleFamily
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic DoublePeak
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
variable {C : BinaryCode 57} {D : Chart C 4 4} {A : FiveFrame D} {v : Fin 5 → V} {d : V}
variable (G : A.Family v d)
def outerSet (d : V) := Finset.univ.filter (fun ξ => dot d ξ≠0)

theorem Family.fibre_energy (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96)
    (hi : Function.Injective (column C)) (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u)
    (ξ : V) (j : dot d ξ≠0) :
    16*((Finset.univ.filter (fun z : edges D => ξ∈(G.N z).active)).card:ℤ)=
    16*((D.group (dotHom ξ)).card:ℤ)-((D.group (dotHom ξ)).card:ℤ)^2 := by
  have nz : ξ≠0 := fun e => j (by simp [e,dot])
  let l := dotHom ξ
  have zg : D.signedGroup l 0=((D.group l).card:ℤ) := by simp [Chart.signedGroup,sign]
  have singular (i : Fin 5) : D.signedGroup l (A.pt i).val=0 := by
    have a := D.atom_sign hk ev ell (rep i) ξ nz
    have cancel : v i+(v i+d)=d := by rw [←add_assoc,(add_eq_zero_iff_eq _ _).mpr rfl,zero_add]
    rw [cancel,D.liftSign_eq] at a
    simp only [sign,if_neg j] at a
    change 2*(D.signedGroup l (A.pt i).val*(if l (v i)=0 then 1 else -1))= -(1+ -1) at a
    split_ifs at a <;> omega
  have row (z : edges D) : (D.signedGroup l z.val)^2=16*(if ξ∈(G.N z).active then 1 else 0) := by
    have wm := walsh_move (D.fibreH z.val) (A.origin v z.val) ξ
    have ss := (by decide : ∀ x : F,sign x=1 ∨ sign x= -1) (dot ξ (A.origin v z.val))
    change walsh (A.liftedHeight v z.val) ξ=_ at wm
    rw [←G.nod,D.walsh_height hk ev ell _ _ nz] at wm
    change walsh (G.N z).T ξ= -2*D.signedGroup l z.val*sign (dot ξ (A.origin v z.val)) at wm
    have vals := (G.N z).outer ξ j
    simp only [Layer.active,Finset.mem_filter,Finset.mem_univ,true_and,show (dot d ξ≠0)=True from propext (iff_true_intro j),true_and]
    rcases ss with s|s <;> rw [s] at wm <;> rcases vals with h|h|h <;>
      rw [h] at wm ⊢ <;> norm_num at wm ⊢ <;> nlinarith only [wm]
  have e := D.signed_power hi l
  rw [A.split_fibres,zg,←Finset.sum_coe_sort (edges D) (fun z => (D.signedGroup l z)^2)] at e
  simp only [singular,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,row,
    ←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at e
  change _+16*((Finset.univ.filter (fun z : edges D => ξ∈(G.N z).active)).card:ℤ)=16*((D.group l).card:ℤ) at e
  change _=16*((D.group l).card:ℤ)-((D.group l).card:ℤ)^2; omega

theorem Family.total_energy (hk : rank C=8) (ev : ∀ x : C,2∣wt x.val) (ell : delta C=96) (ne : d≠0)
    (hi : Function.Injective (column C)) (rep : ∀ i u,D.fibreH (A.pt i).val u=atom (v i) u+atom (v i+d) u) :
    4*(∑ z : edges D,((G.N z).Freq:ℤ))=96-
    (∑ ξ∈outerSet d,walsh G.R.T ξ*sign (dot ξ (∑ i,v i)))-4*G.R.Freq := by
  let J := outerSet d
  let I (ξ : V) := (Finset.univ.filter (fun z : edges D => ξ∈(G.N z).active)).card
  let W := walsh G.R.T
  let χ (ξ : V) := sign (dot ξ (∑ i,v i))
  have eight : J.card=8 := (by decide +kernel : ∀ d : V,d≠0 → (outerSet d).card=8) d ne
  have row (ξ : V) (h : ξ∈J) : 4*(I ξ:ℤ)=12-W ξ*χ ξ-4*(if ξ∈G.R.active then 1 else 0) := by
    have j := (Finset.mem_filter.mp h).2
    have nz : ξ≠0 := fun e => j (by simp [e,dot])
    have eq := G.fibre_energy hk ev ell hi rep ξ j
    change 16*(I ξ:ℤ)=_ at eq
    have tr := A.root_coefficient hk ev ell v ξ nz
    rw [←G.root] at tr
    change W ξ=2*(4-((D.group (dotHom ξ)).card:ℤ))*χ ξ at tr
    have vals := G.R.outer ξ j
    change W ξ=0 ∨ W ξ=8 ∨ W ξ= -8 at vals
    have s := (by decide : ∀ b:F,sign b=1 ∨ sign b= -1) (dot ξ (∑ i,v i))
    change χ ξ=1 ∨ χ ξ= -1 at s
    simp only [Layer.active,Finset.mem_filter,Finset.mem_univ,true_and,show (dot d ξ≠0)=True from propext (iff_true_intro j),true_and]
    change 4*(I ξ:ℤ)=12-W ξ*χ ξ-4*(if W ξ≠0 then 1 else 0)
    rcases s with s|s <;> rw [s] at tr ⊢ <;> rcases vals with a|a|a <;>
      rw [a] at tr ⊢ <;> norm_num at tr ⊢ <;> nlinarith only [tr,eq]
  have inJ (Q : Layer d) : J.filter (fun ξ => ξ∈Q.active)=Q.active := by
    ext ξ; simp only [J,outerSet,Layer.active,Finset.mem_filter,Finset.mem_univ,true_and]; tauto
  have totalI : (∑ ξ∈J,(I ξ:ℤ))=∑ z : edges D,((G.N z).Freq:ℤ) := by
    simp only [I,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [←Finset.sum_filter,inJ]; simp [Layer.Freq]
  have h := Finset.sum_congr (s₁:=J) rfl row
  rw [←Finset.mul_sum,totalI,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,inJ] at h
  simp only [Finset.sum_const,eight,nsmul_eq_mul,mul_one] at h
  exact h

end Binary57.FiveFrame

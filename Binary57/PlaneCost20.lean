import Binary57.PlaneAuxDegree
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open Binary60.Low (supp card_supp)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C:BinaryCode 57} (D:Chart C 6 2)
noncomputable def excess (y:Word 6):=D.auxD y/2
def chooseTwo (i:ℤ):=i*(i-1)/2

theorem bin_even (d:ℤ) (r:ℤ) (b:ℤ) (eq:d=r+2*b) (bit:r=0 ∨ r=1) :
    chooseTwo d=b+2*(b*(b-1)+r*b) := by
  rcases bit with z|z <;> subst r <;> subst d <;> unfold chooseTwo <;> ring_nf <;> omega

theorem aux_cost_formula (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (h:ℕ) (m:D.nConst=2*h+1) :
    let g:=D.auxG h; let d:=D.auxD; let b:=D.excess; let e:=∑ y,b y
    2*e=(∑ y,d y)+((g 0).val:ℤ)-(mass g:ℤ) ∧
    2*((∑ y,b y*(b y-1))+∑ y∈supp g,b y)=(∑ y,chooseTwo (d y))-e := by
  dsimp only
  let g:=D.auxG h; let b:=D.excess
  let r (y:Word 6):ℤ:=D.auxD y%2
  have de (y:Word 6) : D.auxD y=r y+2*b y:=by dsimp [r,b,excess]; omega
  have atz:D.auxD 0=0:=by simp [auxD]
  have rg (y:Word 6) (nz:y≠0) : r y=((g y).val:ℤ):=by
    have v:=congrArg (fun t:F=>(t.val:ℤ)) (D.aux_parity hk ev br hr h m y nz)
    change (((D.auxD y:F).val:ℤ))=((g y).val:ℤ) at v; rw [ZMod.val_intCast] at v; dsimp [r,g]; omega
  have zero:r 0=0:=by simp [r,atz]
  have fix (y:Word 6):r y=((g y).val:ℤ)-((g 0).val:ℤ)*atom 0 y:=by
    by_cases z:y=0
    · subst y; simp [zero,atom]
    · simp [rg y z,atom,z]
  have totalG:(∑ y:Word 6,((g y).val:ℤ))=mass g:=by
    unfold CodeArithmetic.mass; push_cast; rfl
  have sr:(∑ y,r y)=(mass g:ℤ)-((g 0).val:ℤ):=by
    simp_rw [fix]; rw [Finset.sum_sub_distrib,←Finset.mul_sum,totalG]; simp only [atom,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one]
  have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>de y)
  change (∑ y,D.auxD y)=(∑ y,(r y+2*b y)) at eq
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sr] at eq
  change 2*(∑ y,b y)=(∑ y,D.auxD y)+((g 0).val:ℤ)-↑(mass g) ∧
    2*((∑ y,b y*(b y-1))+∑ y∈supp g,b y)=(∑ y,chooseTwo (D.auxD y))-(∑ y,b y)
  constructor
  · omega
  · have rb (y:Word 6):r y*b y=(if g y=1 then b y else 0):=by
      by_cases z:y=0
      · subst y; simp [b,excess,atz]
      · rw [rg y z]; rcases Binary60.Low.bitCases (g y) with t|t <;> simp only [t,ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,ite_true,ite_false,zero_ne_one]
    have c:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _=>bin_even _ _ _ (de y) (by dsimp [r]; omega))
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,rb,←Finset.sum_filter] at c
    have eqs:Finset.univ.filter (fun y=>g y=1)=supp g:=by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Binary60.Low.mem_supp]
      exact (by decide : ∀ t:F,t=1 ↔ t≠0) _
    rw [eqs] at c
    omega
theorem aux_cost20 (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (hf:full C) (h:ℕ) (m:D.nConst=2*h+1) (s:D.markSum≠0) :
    let g:=D.auxG h; let d:=D.auxD; let b:=D.excess; let e:=∑ y,b y
    2*e=36+rho h+((g 0).val:ℤ)-(mass g:ℤ) ∧
    2*((∑ y,b y*(b y-1))+∑ y∈supp g,b y)=(∑ y,chooseTwo (d y))-e := by
  have eq:=D.aux_cost_formula hk ev br hr h m
  dsimp only at eq ⊢; rw [D.aux_mass19 hk ev br hr hf h m s] at eq; exact eq
end Binary57.Chart

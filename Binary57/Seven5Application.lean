import Binary57.Seven5N14
import Binary57.Seven5N18
import Binary57.Seven5N22
import Binary57.SevenPriceApplication
import Binary57.SingularProduct
import Binary57.FiveSevenFrequencies
namespace Binary57.LocalPrices.Seven5
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open Fifteen36 (qPoint)
open scoped BigOperators Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

theorem evenSlice (x:Word 5):2∣v (S (x,1)):=by
  rcases onlyEven x with a|a|a <;> rw [a] <;> decide
theorem evenBound (x:Word 5):v (S (x,1))≤4:=by
  rcases onlyEven x with a|a|a <;> omega

theorem fit_form {ξ:Word 2} (A:Fit M S 1 ξ) : ∃ j:Fin 64,A.coeff=mask16 (form j) := by
  apply complete
  intro i
  have t:=A.nonnegative (S (zeros i,1)) (parityGrid.1 _).1
  rw [zeroRows] at t
  have a:=A.even_coeff (zeros i)
  rw [le_antisymm t.2 t.1,Int.cast_zero] at a
  exact a.symm

theorem local_nonneg (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    {ξ:Word 2} (A:Fit M S 1 ξ) (x:Word 5):
    0≤evenExcess M S A.coeff x ξ :=
  excess_nonneg A hd ev x (parityGrid.1 x).1 (evenBound x) (evenSlice x)

theorem budget (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C))
    (br:delta C=112) (ξ:Word 2) (nz:ξ≠0) (n:ℕ) (size:(D.group (dotHom ξ)).card=n)
    {b:ℤ} (eq:16*b=1116-64*n+(n:ℤ)^2) :
    (∑ x∈Finset.univ.erase 0,D.loss (M.coord x) ξ)=b := by
  have s:=M.loss_total hk ev hi (by omega) ξ nz
  dsimp only at s
  rw [square,size] at s
  omega

theorem origin (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (m:D.nConst=7) (ξ:Word 2) (nz:ξ≠0) (n:ℕ) (size:(D.group (dotHom ξ)).card=n) (lo:6≤n) :
    (D.halfMass (M.coord 0) ξ:F)=((n-6)/4:ℕ) := by
  have l:D.layerMass 0= -3:=by
    have t:=D.heights_plane hk ev (by omega) 0
    change 2*D.layerMass 0=_ at t
    rw [m,show D.qBase 0=0 by simp [qBase,halfBit],show D.aConst 0=0 by simp [aConst]] at t
    norm_num at t; omega
  have g:=M.parity_origin hk ev (by omega) ξ nz
  rw [size,l] at g
  change 4*D.halfMass (M.coord 0) ξ=(n:ℤ)+2*(-3) at g
  have h:(D.halfMass (M.coord 0) ξ:ℤ)=((n-6)/4:ℕ):=by omega
  rw [h,Int.cast_natCast]

variable (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hi:Function.Injective (column C)) (br:delta C=112) (m:D.nConst=7)
    {ξ:Word 2} (nz:ξ≠0)
include hk hd ev hi br m nz in
theorem limit14 (A:Fit M S 1 ξ) (j:Fin 64)
    (f:A.coeff=mask16 (form j)) (size:(D.group (dotHom ξ)).card=14) :
    N14.total j+(∑ x:Word 5,evenExcess M S A.coeff x ξ)≤26 := by
  have c:=N14.checked j
  dsimp only [N14.valid] at c
  exact seven_price A 14 size (row 14 (form j)) (N14.record j) (N14.total j) (base (form j)) 26
    (c.1.imp_right (scalar_check_sound _ _ _ _ _)) rowHeight
    (fun i=>by rw [f,origin M hk ev br m ξ nz 14 size (by decide)]; exact c.2.2 i)
    (fun _=>rfl) (fun _=>rfl)
    (by rw [f,baseEq]; rfl) (budget M hk ev hi br ξ nz 14 size (by decide))
    (fun x=>local_nonneg M hd ev A x) hd ev
include hk hd ev hi br m nz in
theorem limit18 (A:Fit M S 1 ξ) (j:Fin 64)
    (f:A.coeff=mask16 (form j)) (size:(D.group (dotHom ξ)).card=18) :
    N18.total j+(∑ x:Word 5,evenExcess M S A.coeff x ξ)≤18 := by
  have c:=N18.checked j
  dsimp only [N18.valid] at c
  exact seven_price A 18 size (row 18 (form j)) (N18.record j) (N18.total j) (base (form j)) 18
    (c.1.imp_right (scalar_check_sound _ _ _ _ _)) rowHeight
    (fun i=>by rw [f,origin M hk ev br m ξ nz 18 size (by decide)]; exact c.2.2 i)
    (fun _=>rfl) (fun _=>rfl)
    (by rw [f,baseEq]; rfl) (budget M hk ev hi br ξ nz 18 size (by decide))
    (fun x=>local_nonneg M hd ev A x) hd ev
include hk hd ev hi br m nz in
theorem limit22 (A:Fit M S 1 ξ) (j:Fin 64)
    (f:A.coeff=mask16 (form j)) (size:(D.group (dotHom ξ)).card=22) :
    N22.total j+(∑ x:Word 5,evenExcess M S A.coeff x ξ)≤12 := by
  have c:=N22.checked j
  dsimp only [N22.valid] at c
  exact seven_price A 22 size (row 22 (form j)) (N22.record j) (N22.total j) (base (form j)) 12
    (c.1.imp_right (scalar_check_sound _ _ _ _ _)) rowHeight
    (fun i=>by rw [f,origin M hk ev br m ξ nz 22 size (by decide)]; exact c.2.2 i)
    (fun _=>rfl) (fun _=>rfl)
    (by rw [f,baseEq]; rfl) (budget M hk ev hi br ξ nz 22 size (by decide))
    (fun x=>local_nonneg M hd ev A x) hd ev

noncomputable def added (b c d:Word 16) (x:Word 5):ℤ:=
  if v (S (x,1))=4 ∧ poly b x=0 ∧ poly c x=0 ∧ poly d x=0 then 8 else 0

theorem joint_table :
    ∀ i j k:Fin 64,i.val∈N18.survivors→j.val∈N18.survivors→k.val∈N14.survivors→
      (∀ x:Word 5,poly (mask16 (form i)) x+poly (mask16 (form j)) x+poly (mask16 (form k)) x=0) →
      62<N18.total i+N18.total j+N14.total k+
        ∑ x:Word 5,added (mask16 (form i)) (mask16 (form j)) (mask16 (form k)) x := by decide +kernel

end Binary57.LocalPrices.Seven5

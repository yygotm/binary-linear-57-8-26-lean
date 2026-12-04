import Binary57.FiveSevenFrequencies
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
variable {C : BinaryCode 57} (D : Chart C 6 2)
set_option maxRecDepth 8192

theorem large_root_cap (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=112) (hr : Module.finrank F (radical C)=2) (empty : nonsing C=∅)
    (large : 9≤D.nConst) (u:Word 2) (nu:u≠0) :
    0 ≤ D.ht 0 u ∧ D.ht 0 u ≤ 2 := by
  have ne : D.word 0 u ≠ 0 := fun eq=>nu (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp eq))
  have q := D.q_descends hk ev (by omega) 0 u
  have q0 : D.qBase 0=0 := by simp [qBase,halfBit]
  have a := elliptic_root_inequality hk hd ev hf hi br (D.root u) ne
  change 240-19*tval (D.word 0 u).val ≥ 56+2*singularTotal C-tval (D.word 0 u).val at a
  have b := (singular_plane hk ev hf hi D hr).1 br
  rw [empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero] at b
  have t := HyperScores.time_at ev (D.word 0 u)
  rw [HyperScores.time,q,q0,ZMod.val_zero,Nat.cast_zero,sub_zero] at t
  change tval _ = 2*D.ht 0 u+1 at t
  exact ⟨height_nonneg_word hd ev _ ne,by omega⟩

theorem large_frequency (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26)
    (ev : ∀ x:C,2∣wt x.val) (hf : full C) (hi : Function.Injective (column C))
    (br : delta C=112) (hr : Module.finrank F (radical C)=2) (empty : nonsing C=∅)
    (large : 9≤D.nConst) :
    let n := fun ξ : Word 2 => (D.group (dotHom ξ)).card
    let sizes := [n r01,n r10,n r11]
    (D.nConst=9 → sizes.Perm [20,16,12] ∨ sizes.Perm [16,16,16]) ∧
    (D.nConst=11 → sizes.Perm [18,18,10] ∨ sizes.Perm [18,14,14]) ∧
    (D.nConst=13 → sizes.Perm [16,16,12]) ∧
    (D.nConst=15 → sizes.Perm [14,14,14]) := by
  dsimp only
  let n := fun ξ : Word 2 => (D.group (dotHom ξ)).card
  have total:=D.two_group_total
  change (∑ ξ,n ξ)=57 at total
  have nz : n 0=D.nConst := by dsimp [n,nConst]; rw [(dotHom_eq_zero _).mpr rfl]
  rw [sum_four,nz] at total
  have ht (u : Word 2) (hu:u≠0) := D.large_root_cap hk hd ev hf hi br hr empty large u hu
  have weights (u:Word 2) :
      4*D.ht 0 u = ((∑ ξ:Word 2,n ξ*(dot u ξ).val:ℕ):ℤ)-28 := by
    have p:=D.ht_point hk ev (by omega) 0 u
    rw [D.two_root_weight_sum,qBase,map_zero,Submodule.coe_zero,halfBit,hammingNorm_zero] at p
    simpa [n] using p
  have row (u:Word 2) (hu:u≠0) := ht u hu
  obtain ⟨l1,h1⟩:=row r01 (by decide)
  obtain ⟨l2,h2⟩:=row r10 (by decide)
  obtain ⟨l3,h3⟩:=row r11 (by decide)
  have a:=weights r01;have b:=weights r10;have c:=weights r11
  rw [sum_four] at a b c
  change 4*D.ht 0 r01 = ((n 0*0+n r01*1+n r10*0+n r11*1:ℕ):ℤ)-28 at a
  change 4*D.ht 0 r10 = ((n 0*0+n r01*0+n r10*1+n r11*1:ℕ):ℤ)-28 at b
  change 4*D.ht 0 r11 = ((n 0*0+n r01*1+n r10*1+n r11*0:ℕ):ℤ)-28 at c
  simp only [mul_zero,mul_one,zero_add,add_zero,Nat.cast_add] at a b c
  let t (u:Word 2) (hu:u≠0) : Fin 3 := ⟨(D.ht 0 u).toNat,by have h:=row u hu; omega⟩
  let x:=t r01 (by decide)
  let y:=t r10 (by decide)
  let z:=t r11 (by decide)
  have ex : (x.val:ℤ)=D.ht 0 r01 := Int.toNat_of_nonneg l1
  have ey : (y.val:ℤ)=D.ht 0 r10 := Int.toNat_of_nonneg l2
  have ez : (z.val:ℤ)=D.ht 0 r11 := Int.toNat_of_nonneg l3
  have sizes : [n r01,n r10,n r11]=[29-D.nConst-4*y.val,29-D.nConst-4*x.val,29-D.nConst-4*z.val] := by
    have e1:n r01=29-D.nConst-4*y.val:=by omega
    have e2:n r10=29-D.nConst-4*x.val:=by omega
    have e3:n r11=29-D.nConst-4*z.val:=by omega
    rw [e1,e2,e3]
  change (D.nConst=9 → [n r01,n r10,n r11].Perm [20,16,12] ∨ [n r01,n r10,n r11].Perm [16,16,16]) ∧
    (D.nConst=11 → [n r01,n r10,n r11].Perm [18,18,10] ∨ [n r01,n r10,n r11].Perm [18,14,14]) ∧
    (D.nConst=13 → [n r01,n r10,n r11].Perm [16,16,12]) ∧
    (D.nConst=15 → [n r01,n r10,n r11].Perm [14,14,14])
  rw [sizes]
  have sum:=D.root_height_sum hk ev (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro m; rw [m]
    exact (by decide : ∀ a b c:Fin 3,a.val+b.val+c.val=3 →
      [20-4*b.val,20-4*a.val,20-4*c.val].Perm [20,16,12] ∨ [20-4*b.val,20-4*a.val,20-4*c.val].Perm [16,16,16]) x y z (by omega)
  · intro m; rw [m]
    exact (by decide : ∀ a b c:Fin 3,a.val+b.val+c.val=2 →
      [18-4*b.val,18-4*a.val,18-4*c.val].Perm [18,18,10] ∨ [18-4*b.val,18-4*a.val,18-4*c.val].Perm [18,14,14]) x y z (by omega)
  · intro m; rw [m]
    exact (by decide : ∀ a b c:Fin 3,a.val+b.val+c.val=1 →
      [16-4*b.val,16-4*a.val,16-4*c.val].Perm [16,16,12]) x y z (by omega)
  · intro m; rw [m]
    exact (by decide : ∀ a b c:Fin 3,a.val+b.val+c.val=0 →
      [14-4*b.val,14-4*a.val,14-4*c.val].Perm [14,14,14]) x y z (by omega)
end Binary57.Chart

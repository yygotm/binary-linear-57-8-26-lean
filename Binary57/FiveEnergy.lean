import Binary57.FiveLineCap
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem three_walsh (h:Word 2→ℤ) :
    (2*walsh h r01)^2+(2*walsh h r10)^2+(2*walsh h r11)^2 =
    16*(∑ u,(h u)^2)-4*(∑ u,h u)^2 := by
  simp only [walsh,sum_four]
  change (2*(h 0*1+h r01*(-1)+h r10*1+h r11*(-1)))^2+
    (2*(h 0*1+h r01*1+h r10*(-1)+h r11*(-1)))^2+
    (2*(h 0*1+h r01*(-1)+h r10*(-1)+h r11*1))^2=_
  ring

theorem five_energy_lower (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) :
    let n:=fun ξ:Word 2=>((D.group (dotHom ξ)).card:ℤ)
    let e:=fun ξ=>64*n ξ-(n ξ)^2
    2240≤e r01+e r10+e r11 := by
  dsimp only
  let n:=fun ξ:Word 2=>(D.group (dotHom ξ)).card
  have zero:dotHom (0:Word 2)=0:=(dotHom_eq_zero _).mpr rfl
  have z:n 0=5:=by change (D.group (dotHom 0)).card=5; rw [zero]; exact m
  have total:=D.two_group_total; change (∑ ξ,n ξ)=57 at total; rw [sum_four,z] at total
  have shape (u:Word 2) (nz:u≠0) : 28≤wt (D.word 0 u).val ∧ wt (D.word 0 u).val≤44 := by
    have q:=singular_radical_of_unbalanced hk ev ub (D.root u)
    have w:=hd _ (D.word 0 u).property (fun e=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp (Subtype.ext e))))
    have e:=ev (D.word 0 u); unfold halfBit at q; rw [ZMod.natCast_eq_zero_iff] at q
    change 2∣wt (D.word 0 u).val/2 at q; change 26≤wt (D.word 0 u).val at w
    exact ⟨by omega,top _⟩
  have a:=shape r01 (by decide); have b:=shape r10 (by decide); have c:=shape r11 (by decide)
  simp only [D.two_root_weight_sum,sum_four] at a b c
  change 28≤n 0*0+n r01*1+n r10*0+n r11*1 ∧ n 0*0+n r01*1+n r10*0+n r11*1≤44 at a
  change 28≤n 0*0+n r01*0+n r10*1+n r11*1 ∧ n 0*0+n r01*0+n r10*1+n r11*1≤44 at b
  change 28≤n 0*0+n r01*1+n r10*1+n r11*0 ∧ n 0*0+n r01*1+n r10*1+n r11*0≤44 at c
  have low (i:ℕ) (l:8 ≤ i) (u:i≤24) : 32*(i:ℤ)+192≤64*(i:ℤ)-(i:ℤ)^2:=by
    have l':(8:ℤ) ≤ i:=by exact_mod_cast l
    have u':(i:ℤ)≤24:=by exact_mod_cast u
    nlinarith [mul_nonneg (sub_nonneg.mpr l') (sub_nonneg.mpr u')]
  have h:=low (n r01) (by omega) (by omega); have j:=low (n r10) (by omega) (by omega)
  have k:=low (n r11) (by omega) (by omega)
  change 2240≤64*(n r01:ℤ)-(n r01:ℤ)^2+(64*(n r10:ℤ)-(n r10:ℤ)^2)+(64*(n r11:ℤ)-(n r11:ℤ)^2)
  omega

theorem five_impossible (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) : False := by
  have even:=D.small_five_even hk hd ev hf hi branch hr m top
  let s (ξ:Word 2) (z:Word 6):=D.signedGroup (dotHom ξ) z
  have pt (z:Word 6) (nz:z≠0) : (s r01 z)^2+(s r10 z)^2+(s r11 z)^2≤24*D.fv z:=by
    have row:=(D.corner_at hk hd ev (by omega) m even top z nz).2 (D.five_cap_three hk hd ev hf hi branch hr m top z nz)
    have p:=three_walsh (D.ht z)
    rw [D.fourier_height hk ev (by omega) z r01 (by decide),D.fourier_height hk ev (by omega) z r10 (by decide),
      D.fourier_height hk ev (by omega) z r11 (by decide)] at p
    simp only [neg_sq] at p; exact p.trans_le row
  have upper:=Finset.sum_le_sum (s:=Finset.univ.erase (0:Word 6)) (fun z mem=>pt z (Finset.mem_erase.mp mem).1)
  simp only [s,Finset.sum_add_distrib,←Finset.mul_sum,D.signed_energy hi] at upper
  have total:(∑ z∈Finset.univ.erase (0:Word 6),D.fv z)=90:=D.five_off_sum hk ev hf hi branch m
  rw [total] at upper
  have lower:=D.five_energy_lower hk hd ev (by omega) m top; dsimp only at lower; omega
end Binary57.Chart

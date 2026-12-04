import Binary57.SmallParseval
namespace Binary57.Chart.Single
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C : BinaryCode 57} {D : Chart C 6 2} (S : Single D)

 
def perp (ξ : Word 2) : Word 2 := ![ξ 1,ξ 0]

include S in
theorem roots_odd (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (u:Word 2) : D.ht 0 u%2=1 := by
  have h := S.origin hk hd ev ell u
  have eq := sub_eq_zero.mp h
  change heightParity (D.word (S.section5 0) u).val=heightParity (D.word (S.section5 0) 0).val at eq
  rw [map_zero] at eq
  have f0 : heightParity (D.word 0 0).val=1 := by
    change heightParity (D.coords (0:Word 6×Word 2)).val=1
    simp [heightParity,height,halfBit]; decide
  rw [f0] at eq
  change ((D.ht 0 u : ℤ):F)=1 at eq
  exact (ZMod.intCast_eq_intCast_iff' (D.ht 0 u) 1 2).mp (by rwa [Int.cast_one])

include S in
theorem two_sixteens (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (top : ∀ x:C,wt x.val≤44) :
    ∃ a b:Word 2,a≠0 ∧ b≠0 ∧ a≠b ∧ (D.group (dotHom a)).card=16 ∧ (D.group (dotHom b)).card=16 := by
  let n := fun ξ : Word 2 => (D.group (dotHom ξ)).card
  have zero : dotHom (0:Word 2)=0 := (dotHom_eq_zero _).mpr rfl
  have g : n 0=1 := by simp only [n,zero,S.group_eq,Finset.card_singleton]
  have total := D.two_group_total; change (∑ ξ,n ξ)=57 at total; rw [sum_four,g] at total
  have q0 : D.qBase 0=0 := by simp [qBase,halfBit]
  have shape (u:Word 2) (nz:u≠0) : wt (D.word 0 u).val=32 ∨ wt (D.word 0 u).val=40 := by
    have h := D.ht_point hk ev (by omega) 0 u
    simp only [q0,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at h
    have lo := hd _ (D.word 0 u).property (fun e => nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp (Subtype.ext e))))
    change 26≤wt (D.word 0 u).val at lo
    have par := S.roots_odd hk hd ev ell u; have cap := top (D.word 0 u); omega
  have w (u:Word 2) (nz:u≠0) := (D.two_root_weight_sum u) ▸ shape u nz
  have a := w r01 (by decide); have b := w r10 (by decide); have c := w r11 (by decide)
  simp only [sum_four] at a b c
  change n 0*0+n r01*1+n r10*0+n r11*1=32 ∨ n 0*0+n r01*1+n r10*0+n r11*1=40 at a
  change n 0*0+n r01*0+n r10*1+n r11*1=32 ∨ n 0*0+n r01*0+n r10*1+n r11*1=40 at b
  change n 0*0+n r01*1+n r10*1+n r11*0=32 ∨ n 0*0+n r01*1+n r10*1+n r11*0=40 at c
  rcases (show (n r01=16 ∧ n r10=16) ∨ (n r01=16 ∧ n r11=16) ∨ (n r10=16 ∧ n r11=16) by omega) with e|e|e
  · exact ⟨r01,r10,by decide,by decide,by decide,e⟩
  · exact ⟨r01,r11,by decide,by decide,by decide,e⟩
  · exact ⟨r10,r11,by decide,by decide,by decide,e⟩

 

private theorem small_row (T : Word 2 → ℤ) (non : ∀ u,0≤T u) (q:F) (sum : (∑ u,T u)=2*q.val)
    (ξ:Word 2) (ne:ξ≠0) :
    4*(walsh T ξ)^2+16*((((T (perp ξ):ℤ):F)-((T 0:ℤ):F)).val:ℤ)≤16*q.val := by
  have cap (u:Word 2) : T u≤2 := by
    have s := Finset.single_le_sum (s:=Finset.univ) (fun i _ => non i) (Finset.mem_univ u)
    have l := q.val_lt; change q.val<2 at l; omega
  let a (u:Word 2) : Fin 3 := ⟨(T u).toNat,by have := cap u; omega⟩
  have eq (u:Word 2) : (a u:ℤ)=T u := Int.toNat_of_nonneg (non u)
  let t (a b c d : Fin 3) (u : Word 2) : ℤ := if u=0 then a.val else if u=r01 then b.val else if u=r10 then c.val else d.val
  have rep : t (a 0) (a r01) (a r10) (a r11)=T := by
    funext u; rcases ((by decide : ∀ u:Word 2,u=0 ∨ u=r01 ∨ u=r10 ∨ u=r11) u) with h|h|h|h
    all_goals subst u; simp only [t,show r01≠0 by decide,show r10≠0 by decide,show r11≠0 by decide,
      show r10≠r01 by decide,show r11≠r01 by decide,show r11≠r10 by decide,ite_true,ite_false,eq]
  have table : ∀ a b c d:Fin 3,∀ q:F,∀ ξ:Word 2,ξ≠0 → ((a:ℤ)+b+c+d=2*q.val) →
      4*(walsh (t a b c d) ξ)^2+16*((((t a b c d (perp ξ)):F)-((t a b c d 0):F)).val:ℤ)≤16*q.val := by
    dsimp only [t]; decide +kernel
  have e := table (a 0) (a r01) (a r10) (a r11) q ξ ne
  rw [rep] at e; apply e; simp_rw [eq]; rwa [sum_four] at sum

theorem small_signal (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (ell : delta C=112) (y:Word 5) (ny:y≠0) (ξ:Word 2) (ne:ξ≠0) :
    (D.signedGroup (dotHom ξ) (S.section5 y))^2+16*((S.b (perp ξ) y).val:ℤ)≤16*(S.q y).val := by
  have eq := D.fourier_height hk ev (by omega) (S.section5 y) ξ ne
  have r := small_row (S.h y) (S.nonnegative hd ev ny) (S.q y) (S.height_sum hk ev ell y) ξ ne
  change 4*(walsh (D.ht (S.section5 y)) ξ)^2+16*((S.b (perp ξ) y).val:ℤ)≤_ at r
  have sq := congrArg (fun t:ℤ => t^2) eq
  nlinarith only [r,sq]

end Binary57.Chart.Single

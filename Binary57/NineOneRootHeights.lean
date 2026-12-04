import Binary57.NineOneInside
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {C:BinaryCode 57} {D:Chart C 6 2} (M:OneProjection D)

include M in
theorem nine_one_root_heights (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (m:D.nConst=9)
    (u:Word 2) (nu:u≠0) : D.ht 0 u=1 := by
  have v (u:Word 2) (nz:u≠0):1≤D.ht 0 u:=by
    have t:=M.parity 0 0 (Or.inl rfl) u
    change ((D.ht (M.e 0) u:ℤ):F)=1 at t
    rw [map_zero] at t
    have nn:=height_nonneg_word hd ev (D.word 0 u) (fun e=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
    change 0≤D.ht 0 u at nn
    by_contra! z
    have en:D.ht 0 u=0:=by omega
    rw [en,Int.cast_zero] at t
    exact zero_ne_one t
  have t:=D.root_height_sum hk ev (by omega)
  rw [m] at t
  have a:=v r01 (by decide)
  have b:=v r10 (by decide)
  have c:=v r11 (by decide)
  rcases (by decide : ∀ u:Word 2,u≠0→u=r01 ∨ u=r10 ∨ u=r11) u nu with rfl|rfl|rfl <;> omega

theorem nine_one_axis_heights (hk:rank C=8) (ev:∀ x:C,2∣wt x.val)
    (br:delta C=112) (m:D.nConst=9) (six:D.aConst M.G.z=6) (u:Word 2) :
    D.ht M.G.z u=1 := by
  have total:=D.heights_plane hk ev (by omega) M.G.z
  rw [six,m,M.G.one,ZMod.val_one,sum_four] at total
  have p (u:Word 2):1≤D.ht M.G.z u:=by
    have h:=D.ht_point hk ev (by omega) M.G.z u
    rw [M.G.one] at h
    rcases (M.G.good u).1 with f|f <;> rw [f] at h <;> omega
  have a:=p 0; have b:=p r01; have c:=p r10; have d:=p r11
  rcases (by decide : ∀ u:Word 2,u=0 ∨ u=r01 ∨ u=r10 ∨ u=r11) u with rfl|rfl|rfl|rfl <;> omega

theorem outside_product (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hf:full C)
    (hi:Function.Injective (column C)) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (b:F) (y:Word 4) (u:Word 2) (j:Fin 57) (on:(D.word (M.e (bits2 b 1,y)) u).val j≠0):
    let z:=M.e (bits2 b 1,y)
    products (D.word z u) j=20+4*((D.qBase z).val:ℤ)+2*D.layerMass z-9*D.ht z u := by
  dsimp only
  let z:=M.e (bits2 b 1,y)
  let c:=D.word z u
  change c.val j≠0 at on
  change products c j=20+4*((D.qBase z).val:ℤ)+2*D.layerMass z-9*D.ht z u
  have nz:z≠0:=by
    intro e
    exact (by decide : ∀ b:F,bits2 b 1≠0) b (congrArg Prod.fst (M.e.map_eq_zero_iff.mp e))
  have nonrad:c∉radical C:=by
    rw [←D.root_range hr]
    rintro ⟨v,e⟩
    exact nz (congrArg Prod.fst (D.coords.injective e)).symm
  have active:c.val M.G.p=1:=by
    rw [M.G.zero_at ev,←M.image,D.anis_split_pair ev M.e M.form]
    exact (by decide +kernel : ∀ b:F,∀ y:Word 4,qPair xy (bits2 b 1)+wPair 0 y=1) b y
  have a:ones (selected C) c=D.aConst z:=by
    rw [marked_group D hr]
    apply Finset.sum_congr rfl
    intro i mi
    rw [D.eval, (Finset.mem_filter.mp mi).2, AddMonoidHom.zero_apply,add_zero]
  have l:=lambda_counts c
  rw [a,marked_group D hr,M.only] at l
  simp only [Finset.card_singleton,ones,Finset.sum_singleton,active,ZMod.val_one] at l
  change lambda c=((D.nConst:ℤ)-2*1-2*D.aConst z+4*1) at l
  have h:=product_identity hk hf hi ev (by omega) c nonrad j on
  have h':=t_split (ev c)
  change tval c.val=2*D.ht z u+bitOdd c.val at h'
  have o:=odd_sign ev c
  change 2*bitOdd c.val=1+sign (halfBit c.val) at o
  rw [D.q_descends hk ev (by omega) z u] at o
  have bit:sign (D.qBase z)=1-2*((D.qBase z).val:ℤ):=(by decide : ∀ a:F,sign a=1-2*(a.val:ℤ)) _
  rw [bit] at o
  rw [l,h',show gamma C= -32 by rw [gamma,br]; decide] at h
  have v:=D.heights_plane hk ev (by omega) z
  change 2*D.layerMass z=_ at v
  omega
end Binary57.Chart.OneProjection

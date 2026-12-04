import Binary57.Fifteen36Meaning
import Binary57.LargeFrequencies
namespace Binary57.LocalPrices.Fifteen36
open Binary58 BinaryBasics CodeArithmetic Chart PairNormal Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {C:BinaryCode 57} (D:Chart C 6 2)

private theorem peak_table : ∀ a b c d:Fin 5,a.val+b.val+c.val+d.val=8 →
    ((if a.val=4 then 1 else 0)+(if b.val=4 then 1 else 0)+(if c.val=4 then 1 else 0)+(if d.val=4 then (1:ℕ) else 0))≤1 →
    38≤(8:ℤ)^2-((a.val:ℤ)^2+(b.val:ℤ)^2+(c.val:ℤ)^2+(d.val:ℤ)^2) := by decide +kernel

theorem peak_eight (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=15) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (nz:z≠0) (v:D.layerMass z=8) (q:D.qBase z=0) :
    38≤D.loss z r01+D.loss z r10+D.loss z r11 := by
  have va (u:Word 2):0≤D.ht z u ∧ D.ht z u≤4:=by
    have n:=height_nonneg_word hd ev (D.word z u)
      (fun a=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp a)))
    have h:=D.ht_point hk ev (by omega) z u
    rw [q,ZMod.val_zero] at h
    have t:=top (D.word z u)
    change 0≤D.ht z u at n
    omega
  have root (u:Word 2) (nu:u≠0):wt (D.word 0 u).val=28:=by
    have t:=D.root_height_sum hk ev (by omega)
    rw [m] at t
    have h (v:Word 2) (nv:v≠0):= (D.large_root_cap hk hd ev hf hi br hr empty (by omega) v nv).1
    have h1:=h r01 (by decide); have h2:=h r10 (by decide); have h3:=h r11 (by decide)
    have w:=D.ht_point hk ev (by omega) 0 u
    rw [show D.qBase 0=0 by simp [qBase,halfBit],ZMod.val_zero] at w
    rcases (by decide : ∀ v:Word 2,v≠0→v=r01 ∨ v=r10 ∨ v=r11) u nu with a|a|a
      <;> rw [a] at w ⊢ <;> omega
  have one4 (a b:Word 2) (ha:D.ht z a=4) (hb:D.ht z b=4):a=b:=by
    by_contra ab
    have wa:=D.ht_point hk ev (by omega) z a
    have wb:=D.ht_point hk ev (by omega) z b
    rw [q,ZMod.val_zero,ha] at wa
    rw [q,ZMod.val_zero,hb] at wb
    let x:=D.word z a
    let y:=D.word z b
    have sum:x+y=D.word 0 (a+b):=by
      change D.coords (z,a)+D.coords (z,b)=_
      rw [←map_add,Prod.mk_add_mk,show z+z=0 from (add_eq_zero_iff_eq _ _).mpr rfl]
      rfl
    have us:a+b≠0:=fun h=>ab ((add_eq_zero_iff_eq _ _).mp h)
    have norm:=root _ us
    rw [←sum] at norm
    have bound:wt x.val+wt y.val+wt (x+y).val≤114:=by
      have e:=Finset.sum_le_sum (s:=Finset.univ)
        (fun i _=> (by decide : ∀ a b:F,a.val+b.val+(a+b).val≤2) (x.val i) (y.val i))
      simp only [wt,norm_eq_sum,Submodule.coe_add,Pi.add_apply,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e ⊢
      exact e
    change 4*(4:ℤ)=(wt x.val:ℤ)-28+2*0 at wa
    change 4*(4:ℤ)=(wt y.val:ℤ)-28+2*0 at wb
    omega
  let t (u:Word 2) : Fin 5:=⟨(D.ht z u).toNat,by have tt:=va u; omega⟩
  have e (u:Word 2):((t u).val:ℤ)=D.ht z u:=Int.toNat_of_nonneg (va u).1
  have total:(t 0).val+(t r01).val+(t r10).val+(t r11).val=8:=by
    rw [layerMass,sum_four] at v
    exact_mod_cast (show ((t 0).val:ℤ)+(t r01).val+(t r10).val+(t r11).val=8 by rw [e,e,e,e,v])
  have ones : ((if (t 0).val=4 then 1 else 0)+(if (t r01).val=4 then 1 else 0)+
      (if (t r10).val=4 then 1 else 0)+(if (t r11).val=4 then (1:ℕ) else 0))≤1 := by
    have proof (u v:Word 2) (hu:(t u).val=4) (hv:(t v).val=4) : u=v:=by
      apply one4
      · have h:=e u; rw [hu] at h; omega
      · have h:=e v; rw [hv] at h; omega
    split_ifs <;> first | decide | omega |
      (exfalso; first
      | exact (by decide : (0:Word 2)≠r01) (proof 0 r01 ‹(t 0).val=4› ‹(t r01).val=4›)
      | exact (by decide : (0:Word 2)≠r10) (proof 0 r10 ‹(t 0).val=4› ‹(t r10).val=4›)
      | exact (by decide : (0:Word 2)≠r11) (proof 0 r11 ‹(t 0).val=4› ‹(t r11).val=4›)
      | exact (by decide : r01≠r10) (proof r01 r10 ‹(t r01).val=4› ‹(t r10).val=4›)
      | exact (by decide : r01≠r11) (proof r01 r11 ‹(t r01).val=4› ‹(t r11).val=4›)
      | exact (by decide : r10≠r11) (proof r10 r11 ‹(t r10).val=4› ‹(t r11).val=4›))
  have zeta:=peak_table _ _ _ _ total ones
  rw [D.joint_loss,v,sum_four]
  simpa only [e] using zeta

theorem no_fifteen36 (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (m:D.nConst=15) (top:∀ x:C,wt x.val≤44)
    (zero:D.markSum≠0) (g:mass (D.auxG 7)=36) : False := by
  obtain ⟨_,M,at8,_,q⟩:=D.cut_mass_model hk hd ev br hr hf hi empty 7 (by decide) (by decide) m zero g
  let N:MassModel D w:=⟨M.coord,fun z nz=>(M.off z nz).trans (model z)⟩
  have s := (D.large_frequency hk hd ev hf hi br hr empty (by omega)).2.2.2 m
  let n (ξ:Word 2) := (D.group (dotHom ξ)).card
  have exact14 (ξ:Word 2) (nz:ξ≠0):n ξ=14:=by
    have leg:n ξ∈[n r01,n r10,n r11]:=by
      rcases (by decide : ∀ ξ:Word 2,ξ≠0→ξ=r01 ∨ ξ=r10 ∨ ξ=r11) ξ nz with z|z|z <;> rw [z] <;> simp
    simpa using s.mem_iff.mp leg
  let z := M.coord (cutU 7)
  have bound (ξ:Word 2) (nz:ξ≠0):D.loss z ξ≤8:=by
    have size:=exact14 ξ nz
    have a:=N.loss_total hk ev hi (by omega) ξ nz
    dsimp only at a
    rw [square] at a
    change 16*(_)=1212-64*(n ξ:ℤ)+(n ξ:ℤ)^2 at a
    rw [size] at a
    have b:=small_cost N hk hd ev hi (by omega) m ξ nz size
    change 24+D.loss z ξ≤_ at b
    omega
  have non:z≠0:=M.coord.map_ne_zero_iff.mpr (by decide)
  have qz:D.qBase z=0:=(q _).trans (by decide)
  have p:=peak_eight D hk hd ev hf hi br hr empty m top z non at8 qz
  have a:=bound r01 (by decide); have b:=bound r10 (by decide); have c:=bound r11 (by decide)
  omega
end Binary57.LocalPrices.Fifteen36

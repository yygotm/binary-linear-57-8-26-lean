import Binary57.FiveFibres
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks HyperScores
open scoped BigOperators Classical
set_option maxRecDepth 8192
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem five_root_res (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (ub:delta C≠128) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) :
    -4704≤∑ u,res (D.word 0 u) := by
  have data (u:Word 2) (nz:u≠0):=D.height_fin hk hd ev ub top 0 u (fun e=>nz (congrArg Prod.snd (D.coords.map_eq_zero_iff.mp e)))
  obtain ⟨a,ea⟩:=data r01 (by decide); obtain ⟨b,eb⟩:=data r10 (by decide); obtain ⟨c,ec⟩:=data r11 (by decide)
  have sum:=D.root_height_sum hk ev ub; rw [m] at sum
  have lo:=root_corner a b c (by omega)
  rw [ea,eb,ec] at lo; rw [sum_four]
  have z:D.word 0 0=0:=D.coords.map_zero
  rw [z,show res (0:C)= -4549 by norm_num [res,tval_zero,height,halfBit]]
  simp only [D.res_at hk ev ub,show D.qBase 0=0 by simp [qBase,halfBit]]; omega

theorem five_lines_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44) : Binary60.lines C Finset.univ≤19 := by
  have even:=D.small_five_even hk hd ev hf hi branch hr m top
  let off:=Finset.univ.erase (0:Word 6)
  have rows:=Finset.sum_le_sum (s:=off) (fun z hz=>(D.corner_at hk hd ev (by omega) m even top z (Finset.mem_erase.mp hz).1).1)
  have mass:(∑ z∈off,S (D.qBase z))=35:=by
    have e:=D.singular_card hk ev branch
    change (off.filter (fun z=>D.qBase z=0)).card=35 at e
    simp only [S,←Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one,e]; norm_num
  have vs:(∑ z∈off,D.fv z)=90:=D.five_off_sum hk ev hf hi branch m
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,mass,vs] at rows
  have sing:=D.fibre_off hk ev (by omega); rw [m] at sing; change 2*(∑ z∈off,D.singularFibre z)=_ at sing
  have u:=(singular_plane hk ev hf hi D hr).2 branch; rw [m] at u
  have k:=D.hyper_five_few hk hd ev hf hi branch hr m top
  have wrap:=D.five_wrap res
  change (∑ z∈off,∑ u,res (D.word z u))+(∑ u,res (D.word 0 u))=_ at wrap
  have cubic:=(shifted_all hk hf hi ev).2.2
  rw [show (∑ x:C,res x)=(∑ x:C,(tval x.val)^3)-48*(∑ x:C,(height x.val)^2) by
    simp only [res,Finset.sum_sub_distrib,Finset.mul_sum],cubic,five_square hk ev hf hi branch] at wrap
  have root:=D.five_root_res hk hd ev (by omega) m top; omega

theorem five_cap_three (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (branch:delta C=144)
    (hr:Module.finrank F (radical C)=2) (m:D.nConst=5) (top:∀ x:C,wt x.val≤44)
    (z:Word 6) (nz:z≠0) (u:Word 2) : D.ht z u≤3 := by
  have even:=D.small_five_even hk hd ev hf hi branch hr m top
  have opts:=D.even_fv_cases hk hd ev (by omega) m even z nz
  let x:=D.word z u
  have xnz:x≠0:=fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))
  have non (v:Word 2):0≤D.ht z v:=height_nonneg_word hd ev _ (fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e)))
  have le:D.ht z u≤D.fv z:=Finset.single_le_sum (fun v _=>non v) (Finset.mem_univ u)
  by_contra! high
  obtain ⟨q,v⟩:=(opts.resolve_left (by omega)).resolve_left (by omega)
  have four:D.ht z u=4:=by omega
  have weight:=D.ht_point hk ev (by omega) z u; rw [q,four,ZMod.val_one] at weight; norm_num1 at weight
  have w:wt x.val=42:=by change wt (D.word z u).val=42; omega
  have notrad:x∉radical C:=by
    intro hx; have v:=singular_radical_of_unbalanced hk ev (by omega : delta C≠128) hx
    rw [show halfBit x.val=D.qBase z from D.q_descends hk ev (by omega) z u,q] at v; exact one_ne_zero v
  obtain ⟨j,hj⟩:=active_bit xnz
  have time:tval x.val=8:=by have b:=weight_t (ev x); change hammingNorm x.val=42 at w; omega
  have odd:bitOdd x.val=0:=by norm_num [bitOdd,time]
  have p:=(pair_moments hk hf hi ev x j hj).1
  have both:=nonrad_both hk ev x notrad j hj
  have l:=(local_inequality hk hd hf hi ev x j hj).1
  have lb:=(pair_lower hd ev (fun v=>le_trans (top v) (by decide)) x j hj).1
  dsimp only at p l lb
  rw [time] at p l; rw [branch,odd] at both
  have nn:=Binary60.lines_nonneg C (Binary58.outside x.val)
  have bound:=D.five_lines_cap hk hd ev hf hi branch hr m top; omega
end Binary57.Chart

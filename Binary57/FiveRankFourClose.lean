import Binary57.FiveRankFourHit
namespace Binary57.FiveRankFour
open Binary58 BinaryBasics CodeArithmetic Chart
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} {D:Chart C 6 2} (M:MassModel D v)

private def hit (u:ℤ):ℕ:=if u=0 ∨ u=4 then 1 else 0
private theorem capacity : ∀ a b c d:Fin 5, a.val+b.val+c.val+d.val=4 →
    let r:=hit (b.val+d.val)
    let s:=hit (c.val+d.val)
    let t:=hit (b.val+c.val)
    (r+s+t≤1+2*r) ∧ (r+s+t≤1+2*s) ∧ (r+s+t≤1+2*t) := by decide +kernel

include M in
theorem no_rank_four_model (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hi:Function.Injective (column C)) (ub:delta C≠128)
    (org:D.layerMass 0= -2)
    (profile : [(D.group (dotHom r01)).card,(D.group (dotHom r10)).card,(D.group (dotHom r11)).card].Perm [20,16,16]) : False := by
  let n (ξ:Word 2):ℕ := (D.group (dotHom ξ)).card
  have sizes : (n r01=20 ∧ n r10=16 ∧ n r11=16) ∨
      (n r01=16 ∧ n r10=20 ∧ n r11=16) ∨
      (n r01=16 ∧ n r10=16 ∧ n r11=20) := by
    have mem (a:ℕ) (ma:a∈[n r01,n r10,n r11]):a=20 ∨ a=16 := by
      simpa using profile.mem_iff.mp ma
    have a:=mem (n r01) (by simp)
    have b:=mem (n r10) (by simp)
    have c:=mem (n r11) (by simp)
    have t:=profile.sum_eq
    simp only [List.sum_cons,List.sum_nil,add_zero] at t
    change n r01+(n r10+n r11)=52 at t
    omega
  have r:=hit_count M hk hd ev hi ub org r01 (by decide) (by change n r01=20 ∨ n r01=16; tauto)
  have s:=hit_count M hk hd ev hi ub org r10 (by decide) (by change n r10=20 ∨ n r10=16; tauto)
  have t:=hit_count M hk hd ev hi ub org r11 (by decide) (by change n r11=20 ∨ n r11=16; tauto)
  let Z:=Finset.univ.filter (fun x:Word 6=>v x=4)
  let h (ξ:Word 2) (z:Word 6):ℕ:= if z∈hits M ξ then 1 else 0
  have cap (z:Word 6) : h r01 z+h r10 z+h r11 z ≤ (if z∈Z then 1 else 0)+2*h r01 z ∧
      h r01 z+h r10 z+h r11 z ≤ (if z∈Z then 1 else 0)+2*h r10 z ∧
      h r01 z+h r10 z+h r11 z ≤ (if z∈Z then 1 else 0)+2*h r11 z := by
    by_cases hv:v z=4
    · have zn:z≠0:=fun q=>by subst z; exact (by decide : v 0≠4) hv
      have vz:=M.off z zn; rw [hv] at vz
      let H (u:Word 2):ℤ:=D.ht (M.coord z) u
      have p (u:Word 2):0≤H u:=height_nonneg_word hd ev _ (fun e=>zn (M.coord.map_eq_zero_iff.mp
        (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))))
      have sum:H 0+H r01+H r10+H r11=4:=by rwa [layerMass,sum_four] at vz
      have nz (u:Word 2): (H u).toNat<5 := by
        have a:=p r01
        have b:=p r10
        have c:=p r11
        have d:=p 0
        rcases (by decide : ∀ u:Word 2,u=0 ∨ u=r01 ∨ u=r10 ∨ u=r11) u with w|w|w|w <;> rw [w] <;> omega
      let T (u:Word 2):Fin 5:=⟨(H u).toNat,nz u⟩
      have e (u:Word 2):((T u).val:ℤ)=H u:=Int.toNat_of_nonneg (p u)
      have ind (ξ:Word 2):h ξ z=hit (D.halfMass (M.coord z) ξ) := by simp [h,hits,hit,hv]
      have x:=capacity (T 0) (T r01) (T r10) (T r11) (by exact_mod_cast (show ((T 0).val:ℤ)+(T r01).val+(T r10).val+(T r11).val=4 by rw [e,e,e,e,sum]))
      simp only [e] at x
      simp only [ind,Z,Finset.mem_filter,Finset.mem_univ,true_and,hv,ite_true,H] at x ⊢
      unfold halfMass
      simp only [sum_four,show dot r01 0=0 by decide,show dot r01 r01=1 by decide,show dot r01 r10=0 by decide,
        show dot r01 r11=1 by decide,show dot r10 0=0 by decide,show dot r10 r01=0 by decide,
        show dot r10 r10=1 by decide,show dot r10 r11=1 by decide,show dot r11 0=0 by decide,
        show dot r11 r01=1 by decide,show dot r11 r10=1 by decide,show dot r11 r11=0 by decide,
        zero_ne_one,ite_false,ite_true,zero_add,add_zero]
      exact x
    · simp [h,hits,Z,hv]
  have a:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>(cap z).1)
  have b:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>(cap z).2.1)
  have c:=Finset.sum_le_sum (s:=Finset.univ) (fun z _=>(cap z).2.2)
  have total (ξ:Word 2):(∑ z:Word 6,h ξ z)=(hits M ξ).card:=by simp [h]
  have f:(∑ z:Word 6,if z∈Z then (1:ℕ) else 0)=7:=by simpa [Z] using model_four_count
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,total,f] at a b c
  change (hits M r01).card= (if n r01=20 then 4 else 6) at r
  change (hits M r10).card= (if n r10=20 then 4 else 6) at s
  change (hits M r11).card= (if n r11=20 then 4 else 6) at t
  rcases sizes with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;> norm_num [x,y,z] at r s t <;> omega
end Binary57.FiveRankFour

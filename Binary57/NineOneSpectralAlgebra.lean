import Binary57.NineOneAggregate
namespace Binary57.NineOneAggregate
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

 

theorem make_distribution (p:Bool) (d E:ℕ) (x:Totals) (a:Fin 9→ℤ) (B:ℕ)
    (hn:∀ i,0≤a i)
    (h0:a 3+a 7=3+x.singOdd) (h1:a 2+a 6=4+x.otherOdd)
    (h2:a 6=x.otherThree) (h3:a 7=x.singThree) (h4:a 8=E)
    (h5:a 3+2*a 5+3*a 7=35) (h6:a 2+2*a 4+3*a 6+4*a 8=76)
    (h7:a 1+a 3+a 5+a 7=111) (h8:a 0+a 2+a 4+a 6+a 8=144)
    (hp:p=true→3+x.singOdd+(4+x.otherOdd)+1≤32)
    (hg:x.gap4=(if d=1 then 2 else 0)) (hf:x.fours=0)
    (hs:x.square+71+8*E=223)
    (hc:(∑ i:Fin 9,a i*(i.val:ℤ)^3)=6117-24*B)
    (b11:11≤B) (b25:E>0→25≤B) :
    distribution p d E x=some (List.ofFn (fun i=> (a i).toNat)) := by
  have per:¬(p=true ∧ (3+(x.singOdd:ℤ))+(4+(x.otherOdd:ℤ))+1>32) := by
    intro h
    have x:=hp h.1
    omega
  have ct0 : ((35:ℤ)-(3+(x.singOdd:ℤ))-2*x.singThree)%2=0 := by omega
  have ct1 : ((76:ℤ)-(4+(x.otherOdd:ℤ))-2*x.otherThree-4*E)%2=0 := by omega
  have a3:a 3=3+x.singOdd-x.singThree:=by omega
  have a5:a 5=(35-(3+(x.singOdd:ℤ))-2*x.singThree)/2:=by omega
  have a7:a 7=x.singThree:=h3
  have a1:a 1=111-a 3-a 5-a 7:=by omega
  have a2:a 2=4+x.otherOdd-x.otherThree:=by omega
  have a6:a 6=x.otherThree:=h2
  have a8:a 8=E:=h4
  have a4:a 4=(76-(4+(x.otherOdd:ℤ))-2*x.otherThree-4*E)/2:=by omega
  have a0:a 0=144-a 2-a 6-a 8-a 4:=by omega
  let L:=List.ofFn a
  have lv:L=[a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8]:=by
    unfold L
    simp only [List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one]
    rfl
  have w:(List.range 9).map (fun i:ℕ=>L[i]!*((i:ℤ)^3))=
      List.ofFn (fun i:Fin 9=>a i*(i.val:ℤ)^3) := by
    have e : List.range 9=(List.finRange 9).map Fin.val := by decide
    rw [List.ofFn_eq_map,e,List.map_map]
    apply List.map_congr_left
    intro i _
    have hi:i.val<L.length:=by simp [L]
    have el : L[i.val]! = a i := by
      rw [getElem!_pos L i.val hi]
      exact List.getElem_ofFn _
    rw [Function.comp_apply,el]
  have z:((List.range 9).map (fun i:ℕ=>L[i]!*((i:ℤ)^3))).sum =6117-24*B := by
    rw [w,List.sum_ofFn,hc]
  have any:L.any (fun s=>decide (s<0))=false := by
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨r,hr,p⟩:=List.any_eq_true.mp t
    obtain ⟨i,e⟩:=List.mem_ofFn.mp hr
    have o:=hn i
    rw [←e] at p
    exact not_lt_of_ge o (of_decide_eq_true p)
  unfold distribution
  dsimp only
  rw [if_neg per,if_neg (by omega : ¬(x.gap4 ≠ _ ∨ x.fours ≠ 0 ∨ x.square+71+8*E≠223)),
    if_neg (show ¬(((35:ℤ)-(3+(x.singOdd:ℤ))-2*x.singThree)%2≠0 ∨
      ((76:ℤ)-(4+(x.otherOdd:ℤ))-2*x.otherThree-4*E)%2≠0) from fun h=>h.elim (fun e=>e ct0) (fun e=>e ct1))]
  have ex:
      [144-(4+x.otherOdd-x.otherThree:ℤ)-x.otherThree-E-
         (76-(4+(x.otherOdd:ℤ))-2*x.otherThree-4*E)/2,
       111-(3+x.singOdd-x.singThree:ℤ)-(35-(3+(x.singOdd:ℤ))-2*x.singThree)/2-x.singThree,
       4+x.otherOdd-x.otherThree,3+x.singOdd-x.singThree,
       (76-(4+(x.otherOdd:ℤ))-2*x.otherThree-4*E)/2,
       (35-(3+(x.singOdd:ℤ))-2*x.singThree)/2,x.otherThree,x.singThree,E]=L := by
    rw [lv]
    conv_rhs =>
      rw [a0,a1,a2,a3,a4,a5,a6,a7,a8]
  rw [ex,z,any]
  have b:(6117-(6117-24*(B:ℤ)))/24=B:=by omega
  have q:(6117-(6117-24*(B:ℤ)))%24=0:=by omega
  rw [b,q]
  have nn:¬(false=true ∨ (0:ℤ)≠0 ∨ (B:ℤ)<11 ∨ E>0 ∧ (B:ℤ)<25):=by
    simp only [Bool.false_eq_true,ne_eq,not_true_eq_false,false_or]
    intro t
    rcases t with h|⟨a,k⟩
    · omega
    · have r:=b25 a; omega
  simp only [if_neg nn,L,List.map_ofFn]
  rfl

end Binary57.NineOneAggregate

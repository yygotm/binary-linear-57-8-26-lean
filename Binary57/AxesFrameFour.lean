import Binary57.AxesFrameNormal
namespace Binary57.Chart.AxesFrame
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2450000

def normalFour : Finset P:=
  {(unit 2 0,0),(unit 2 0,unit 2 0),(unit 2 0+unit 2 1,unit 2 0),
    (unit 2 0,unit 2 1),(unit 2 1,unit 2 1)}

private theorem extension' {a b:Plane} (an:a≠0) (bn:b≠0) (ab:a≠b):
    ∃ E:Plane≃ₗ[F] Plane,E (unit 2 0)=a ∧ E (unit 2 1)=b :=by
  let P:=pairSpan a b
  have i:Function.Injective P:=pairSpan_injective a b an bn ab
  exact ⟨LinearEquiv.ofBijective P ⟨i,Finite.surjective_of_injective i⟩,
    by change pairSpan a b (unit 2 0)=a; simp [pairSpan,unit],
    by change pairSpan a b (unit 2 1)=b; simp [pairSpan,unit]⟩

private theorem four_first {S:Finset P} (H:Frame S) (high:(S.filter grid).card=4)
    (first:(S.filter firstAxis).card=1):
    ∃ E:P≃ₗ[F] P,PreservesBlocks E ∧ normalFour.map E.toEquiv.toEmbedding=S :=by
  let G:=S.filter grid
  obtain ⟨X,xx⟩:=Finset.card_eq_one.mp first
  have has:X∈S.filter firstAxis:=xx.symm ▸ Finset.mem_singleton_self _
  have x0:X.2=0:=(Finset.mem_filter.mp has).2
  let a:=X.1
  have an:a≠0:=fun h=>
    have e:X=0:=Prod.ext h x0
    H.no0 (e ▸ (Finset.mem_filter.mp has).1)
  have sg:S={X}∪G:=by
    have o: (S.filter secondAxis).card=0:=by
      have s:=(split_frame H).2
      rw [H.card,high,first] at s
      omega
    have l:= (split_frame H).1
    rw [xx,Finset.card_eq_zero.mp o,Finset.union_empty] at l
    exact l
  have ds:Disjoint ({X}:Finset P) G:=by
    rw [Finset.disjoint_left]
    intro p hp hin
    have z:p=X:=Finset.mem_singleton.mp hp
    exact (Finset.mem_filter.mp hin).2.2 (z.symm ▸ x0)
  have sum:∑ p∈G,p=X:=by
    have v:=H.sum
    rw [sg,Finset.sum_union ds,Finset.sum_singleton] at v
    let R:P:=∑ p∈G,p
    have eq1 (i:Fin 2):X.1 i+R.1 i=0:=congrArg (fun z:P=>z.1 i) v
    have eq2 (i:Fin 2):X.2 i+R.2 i=0:=congrArg (fun z:P=>z.2 i) v
    have h : ∀ a b:F,a+b=0→b=a:=by decide
    change R=X
    exact Prod.ext (funext (fun i=>h _ _ (eq1 i))) (funext (fun i=>h _ _ (eq2 i)))
  let column (y:Plane):Finset P :=G.filter (fun p=>p.2=y)
  have gmem (p:P) (m:p∈G):grid p:=(Finset.mem_filter.mp m).2
  have y0:column 0=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (gmem p (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
  have each (y:Plane):(column y).card≤3:=by
    let R:Finset Plane:=(column y).image Prod.fst
    have h:R.card=(column y).card:=Finset.card_image_of_injOn (by
      intro p hp q hq eq
      exact Prod.ext eq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
    have c:R⊆Finset.univ.erase 0:=by
      intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_erase.mpr ⟨(gmem u (Finset.mem_filter.mp hu).1).1,Finset.mem_univ _⟩
    rw [←h]
    exact (Finset.card_le_card c).trans (by decide)
  have wc:∑ y:Plane,(column y).card=4:=by
    have v:=Finset.sum_fiberwise_of_maps_to (s:=G) (t:=(Finset.univ:Finset Plane))
      (g:=fun p:P=>p.2) (fun _ _=>Finset.mem_univ _) (fun _=>(1:ℕ))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at v
    change (∑ y:Plane,(column y).card)=G.card at v
    exact v.trans high
  have wsum:∑ y:Plane,(column y).card • y=0:=by
    have v:=Finset.sum_fiberwise_of_maps_to (s:=G) (t:=(Finset.univ:Finset Plane))
      (g:=fun p:P=>p.2) (fun _ _=>Finset.mem_univ _) (fun p:P=>p.2)
    have e (y:Plane):(∑ p∈column y,p.2)= (column y).card • y:=by
      rw [Finset.sum_congr rfl (fun p hp=>(Finset.mem_filter.mp hp).2),Finset.sum_const]
    simp only [←e,column]
    rw [v]
    have q:=congrArg Prod.snd sum
    simpa only [Prod.snd_sum] using q.trans x0
  have nums : ∀ f:Plane→ℕ,(∀ y,f y≤3)→f 0=0→(∑ y,f y)=4→
      (∑ y,f y • y)=0→∃ b c:Plane,b≠0∧c≠0∧b≠c∧f b=2∧f c=2 :=by
    intro f cap zer t s
    let A:=unit 2 0
    let B:=unit 2 1
    let U:Fin 4≃Plane:=Equiv.ofBijective (![0,A,B,A+B]:Fin 4→Plane) (by decide)
    rw [←Equiv.sum_comp U f,Fin.sum_univ_four] at t
    rw [←Equiv.sum_comp U (fun y=>f y • y),Fin.sum_univ_four] at s
    change f 0+f A+f B+f (A+B)=4 at t
    change f 0 • (0:Plane)+f A • A+f B • B+f (A+B) • (A+B)=0 at s
    have chk : ∀ i j k:Fin 4,i.val+j.val+k.val=4→
        i.val • A+j.val • B+k.val • (A+B)=0→
        (i.val=2∧j.val=2)∨(i.val=2∧k.val=2)∨(j.val=2∧k.val=2):=by decide +kernel
    rw [zer,zero_add] at t
    rw [zer,zero_smul,zero_add] at s
    rcases chk ⟨_,by have c:=cap A; omega⟩ ⟨_,by have c:=cap B; omega⟩
      ⟨_,by have c:=cap (A+B); omega⟩ t s with e|e|e
    · exact ⟨A,B,by decide,by decide,by decide,e.1,e.2⟩
    · exact ⟨A,A+B,by decide,by decide,by decide,e.1,e.2⟩
    · exact ⟨B,A+B,by decide,by decide,by decide,e.1,e.2⟩
  obtain ⟨b,c,bn,cn,bc,b2,c2⟩:=nums (fun y=>(column y).card) each (by rw [y0]; rfl) wc wsum
  have dj:Disjoint (column b) (column c):=Finset.disjoint_left.mpr (fun z p q=>
    bc ((Finset.mem_filter.mp p).2.symm.trans (Finset.mem_filter.mp q).2))
  have gl:G=column b∪column c:=by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · rw [Finset.card_union_of_disjoint dj,b2,c2,high]
  obtain ⟨Y,Z,yz,yzC⟩:=Finset.card_eq_two.mp b2
  obtain ⟨V,W,vw,vwC⟩:=Finset.card_eq_two.mp c2
  have loc {x:P} {d:Plane} (m:x∈column d):x.2=d ∧ x.1≠0:=
    ⟨(Finset.mem_filter.mp m).2,(gmem x (Finset.mem_filter.mp m).1).1⟩
  have y:=loc (show Y∈column b by rw [yzC]; simp)
  have z:=loc (show Z∈column b by rw [yzC]; simp)
  have v:=loc (show V∈column c by rw [vwC]; simp)
  have w:=loc (show W∈column c by rw [vwC]; simp)
  have yzne:Y.1≠Z.1:=fun h=>yz (Prod.ext h (y.1.trans z.1.symm))
  have vwne:V.1≠W.1:=fun h=>vw (Prod.ext h (v.1.trans w.1.symm))
  let d:=Y.1+Z.1
  have dn:d≠0:=fun h=>yzne ((add_eq_zero_iff_eq _ _).mp h)
  have de:d+(V.1+W.1)=a:=by
    rw [gl,Finset.sum_union dj,yzC,vwC,Finset.sum_pair yz,Finset.sum_pair vw] at sum
    exact congrArg Prod.fst sum
  have da:d≠a:=fun h=>vwne ((add_eq_zero_iff_eq _ _).mp
    (add_left_cancel (de.trans (h.symm.trans (add_zero _).symm))))
  obtain ⟨E,e0,e1⟩:=extension' an dn (Ne.symm da)
  obtain ⟨F0,f0,f1⟩:=extension' bn cn bc
  let A:=E.prodCongr F0
  have e01:E (unit 2 0+unit 2 1)=V.1+W.1:=by
    rw [map_add,e0,e1,←de]
    calc
      _=(d+d)+(V.1+W.1):=by abel
      _=_:=by rw [show d+d=0 by funext i; change _+_= (0:F); exact CharTwo.add_self_eq_zero _,zero_add]
  have swap {u v d:Plane} (un:u≠0) (vn:v≠0) (uv:u≠v) (e:u+v=d)
      (a d':Plane) (an:a≠0) (a0:a≠d) (dn:d'≠0) (ah:a+d'=d):
      (u=a∧v=d')∨(v=a∧u=d') :=
    (axis_pair_identification u v a d' un vn an dn uv (e.trans ah.symm)).elim
      Or.inl (fun r=>Or.inr ⟨r.2,r.1⟩)
  have ea:Y.1=a∧Z.1=a+d ∨ Z.1=a∧Y.1=a+d:=by
    refine swap y.2 z.2 yzne rfl a (a+d) an da.symm ?_ ?_
    · exact fun h=>da ((add_eq_zero_iff_eq _ _).mp h).symm
    · rw [←add_assoc,show a+a=0 by funext i; change _+_= (0:F); exact CharTwo.add_self_eq_zero _,zero_add]
  have eb:V.1=a∧W.1=d ∨ W.1=a∧V.1=d:=by
    refine swap v.2 w.2 vwne rfl a d an ?_ dn ?_
    · intro h
      apply dn
      have eq:d+(V.1+W.1)=0+(V.1+W.1):=de.trans (h.trans (zero_add _).symm)
      exact add_right_cancel eq
    · exact (e01.symm.trans (by rw [map_add,e0,e1])).symm
  have er:A (unit 2 0,0)=X:=Prod.ext e0 (F0.map_zero.trans x0.symm)
  have part1:({A (unit 2 0,unit 2 0),A (unit 2 0+unit 2 1,unit 2 0)}:Finset P)={Y,Z}:=by
    have v1:A (unit 2 0,unit 2 0)=(a,b):=Prod.ext e0 f0
    have v2:A (unit 2 0+unit 2 1,unit 2 0)=(a+d,b):=Prod.ext (by change E (unit 2 0+unit 2 1)=a+d; rw [map_add,e0,e1]) f0
    rw [v1,v2]
    rcases ea with h|h
    · rw [←show Y=(a,b) from Prod.ext h.1 y.1,←show Z=(a+d,b) from Prod.ext h.2 z.1]
    · rw [←show Z=(a,b) from Prod.ext h.1 z.1,←show Y=(a+d,b) from Prod.ext h.2 y.1,Finset.pair_comm]
  have part2:({A (unit 2 0,unit 2 1),A (unit 2 1,unit 2 1)}:Finset P)={V,W}:=by
    have v1:A (unit 2 0,unit 2 1)=(a,c):=Prod.ext e0 f1
    have v2:A (unit 2 1,unit 2 1)=(d,c):=Prod.ext e1 f1
    rw [v1,v2]
    rcases eb with h|h
    · rw [←show V=(a,c) from Prod.ext h.1 v.1,←show W=(d,c) from Prod.ext h.2 w.1]
    · rw [←show W=(a,c) from Prod.ext h.1 w.1,←show V=(d,c) from Prod.ext h.2 v.1,Finset.pair_comm]
  refine ⟨A,fun x=>and_congr (not_congr E.map_eq_zero_iff) (not_congr F0.map_eq_zero_iff),?_⟩
  have P:(normalFour.map A.toEquiv.toEmbedding)=
      {A (unit 2 0,0)}∪{A (unit 2 0,unit 2 0),A (unit 2 0+unit 2 1,unit 2 0)}∪
      {A (unit 2 0,unit 2 1),A (unit 2 1,unit 2 1)}:=by
    ext x
    simp only [normalFour,Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply,
      LinearEquiv.coe_toEquiv,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
    tauto
  rw [P,er,part1,part2,←yzC,←vwC,Finset.union_assoc,←gl,←sg]

theorem normal_form_four {S:Finset P} (H:Frame S) (high:(S.filter grid).card=4):
    ∃ E:P≃ₗ[F] P,PreservesBlocks E ∧ normalFour.map E.toEquiv.toEmbedding=S :=by
  by_cases first:(S.filter firstAxis).card=1
  · exact four_first H high first
  let U:=S.map exchange.toEquiv.toEmbedding
  have fmap (p q:P→Prop) [DecidablePred p] [DecidablePred q] (law:∀ x,q (exchange x)↔p x):
      (U.filter q).card=(S.filter p).card:=by
    have f:U.filter q=(S.filter p).map exchange.toEquiv.toEmbedding:=by
      ext x
      simp only [U,Finset.mem_filter,Finset.mem_map]
      change ((∃ y∈S,exchange y=x) ∧ q x) ↔∃ y,(y∈S ∧ p y) ∧ exchange y=x
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,h⟩
        exact ⟨y,⟨hy,(law y).mp h⟩,rfl⟩
      · rintro ⟨y,⟨hy,h⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,(law y).mpr h⟩
    rw [f,Finset.card_map]
  have q1:(U.filter firstAxis).card=1:=by
    rw [fmap secondAxis firstAxis (fun _=>Iff.rfl)]
    have eq:=(split_frame H).2
    rw [H.card,high] at eq
    omega
  have ex:PreservesBlocks exchange:=fun _=>and_comm
  have q2:(U.filter grid).card=4:=(fmap _ _ ex).trans high
  obtain ⟨E,e,h⟩:=four_first (frame_map H exchange) q2 q1
  refine ⟨E.trans exchange.symm,fun x=>(ex (exchange.symm (E x))).symm.trans
    (by rw [exchange.apply_symm_apply]; exact e x),?_⟩
  change normalFour.map (E.toEquiv.toEmbedding.trans exchange.symm.toEquiv.toEmbedding)=S
  change normalFour.map E.toEquiv.toEmbedding=S.map exchange.toEquiv.toEmbedding at h
  rw [←Finset.map_map,h]
  ext x
  simp

end Binary57.Chart.AxesFrame

import Binary57.AxesFrame
namespace Binary57.Chart.AxesFrame
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic WittCoordinates
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def normalFrame : Finset P :=
  {(unit 2 0,0),(unit 2 1,0),(0,unit 2 0),(unit 2 0,unit 2 1),
    (unit 2 1,unit 2 0+unit 2 1)}

def PreservesBlocks (E:P≃ₗ[F] P):Prop:=∀ x,grid (E x)↔grid x

private theorem extension {a b:Plane} (an:a≠0) (bn:b≠0) (ab:a≠b):
    ∃ E:Plane≃ₗ[F] Plane,E (unit 2 0)=a ∧ E (unit 2 1)=b :=by
  let P:=pairSpan a b
  have inj:Function.Injective P:=pairSpan_injective a b an bn ab
  exact ⟨LinearEquiv.ofBijective P ⟨inj,Finite.surjective_of_injective inj⟩,
    by change pairSpan a b (unit 2 0)=a; simp [pairSpan,unit],
    by change pairSpan a b (unit 2 1)=b; simp [pairSpan,unit]⟩

private theorem framed {S:Finset P} (H:Frame S) (high:(S.filter grid).card=2)
    (first:(S.filter firstAxis).card=2) (second:(S.filter secondAxis).card=1):
    ∃ E:P≃ₗ[F] P,PreservesBlocks E ∧ normalFrame.map E.toEquiv.toEmbedding=S :=by
  obtain ⟨A,B,ab,h⟩:=Finset.card_eq_two.mp first
  obtain ⟨C0,k⟩:=Finset.card_eq_one.mp second
  obtain ⟨G,H0,gh,g⟩:=Finset.card_eq_two.mp high
  have mk {x:P} (hx:x∈S.filter firstAxis):x.2=0 ∧ x.1≠0:=by
    have le: x.2=0:=(Finset.mem_filter.mp hx).2
    refine ⟨le,fun t=>?_⟩
    have e:x=0:=Prod.ext t le
    exact H.no0 (e ▸ (Finset.mem_filter.mp hx).1)
  have mA:A.2=0 ∧ A.1≠0:=mk (by rw [h]; simp)
  have mB:B.2=0 ∧ B.1≠0:=mk (by rw [h]; simp)
  have mC:C0.1=0 ∧ C0.2≠0:=by
    have hc:C0∈S.filter secondAxis:=by rw [k]; simp
    have f:C0.1=0:=(Finset.mem_filter.mp hc).2
    refine ⟨f,fun t=>?_⟩
    have e:C0=0:=Prod.ext f t
    exact H.no0 (e ▸ (Finset.mem_filter.mp hc).1)
  have mG:grid G:=(Finset.mem_filter.mp (show G∈S.filter grid by rw [g]; simp)).2
  have mH:grid H0:=(Finset.mem_filter.mp (show H0∈S.filter grid by rw [g]; simp)).2
  let a:Plane:=A.1
  let b:Plane:=B.1
  let d:Plane:=C0.2
  have an:a≠0:=mA.2
  have bn:b≠0:=mB.2
  have dn:d≠0:=mC.2
  have ca:A=(a,0):=Prod.ext rfl mA.1
  have cb:B=(b,0):=Prod.ext rfl mB.1
  have cc:C0=(0,d):=Prod.ext mC.1 rfl
  have ab':a≠b:=fun z=>ab (Prod.ext z (mA.1.trans mB.1.symm))
  have all:S={A,B}∪{C0}∪{G,H0}:=by
    rw [←h,←k,←g]
    exact (split_frame H).1
  have gives:A+B+C0+G+H0=0:=by
    have sum:=H.sum
    rw [all] at sum
    have first:C0∉({A,B}:Finset P):=by
      intro e
      simp only [Finset.mem_insert,Finset.mem_singleton] at e
      rcases e with e|e
      · exact dn ((congrArg Prod.snd e).trans mA.1)
      · exact dn ((congrArg Prod.snd e).trans mB.1)
    have g0:G∉({A,B}∪{C0}:Finset P):=by
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨⟨fun e=>mG.2 (e.symm ▸ mA.1),fun e=>mG.2 (e.symm ▸ mB.1)⟩,fun e=>mG.1 (e.symm ▸ mC.1)⟩
    have h0:H0∉({A,B}∪{C0}:Finset P):=by
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨⟨fun e=>mH.2 (e.symm ▸ mA.1),fun e=>mH.2 (e.symm ▸ mB.1)⟩,fun e=>mH.1 (e.symm ▸ mC.1)⟩
    have dj:Disjoint ({A,B}∪{C0}:Finset P) {G,H0}:=by
      rw [Finset.disjoint_left]
      intro x l r
      simp only [Finset.mem_insert,Finset.mem_singleton] at r
      rcases r with rfl|rfl
      · exact g0 l
      · exact h0 l
    rw [Finset.sum_union dj,Finset.sum_union (by simpa only [Finset.disjoint_singleton_right] using first),
      Finset.sum_insert (by simpa only [Finset.mem_singleton] using ab),Finset.sum_singleton,Finset.sum_singleton,
      Finset.sum_insert (by simpa only [Finset.mem_singleton] using gh),Finset.sum_singleton] at sum
    simpa only [add_assoc] using sum
  have x:G.1+H0.1=a+b:=by
    have e:=congrArg Prod.fst gives
    simp only [Prod.fst_add,ca,cb,cc,add_zero,Prod.fst_zero] at e
    have r:(a+b)+(G.1+H0.1)=0:=by rw [←add_assoc]; exact e
    exact ((add_eq_zero_iff_eq _ _).mp r).symm
  have y:G.2+H0.2=d:=by
    have e:=congrArg Prod.snd gives
    simp only [Prod.snd_add,mA.1,mB.1,zero_add,Prod.snd_zero] at e
    have r:d+(G.2+H0.2)=0:=by rw [←add_assoc]; exact e
    exact ((add_eq_zero_iff_eq _ _).mp r).symm
  have fit (a b:Plane) (an:a≠0) (bn:b≠0) (ab:a≠b)
      (fst:a=G.1) (snd:b=H0.1) (aA:(a,0)=A ∨ (a,0)=B) (bB:(b,0)=A ∨ (b,0)=B):
       ∃ E:P≃ₗ[F] P,PreservesBlocks E ∧ normalFrame.map E.toEquiv.toEmbedding=S :=by
    obtain ⟨e,e0,e1⟩:=extension an bn ab
    have ne:d≠G.2:=by
      intro t
      have hh:G.2+H0.2=G.2+0:=y.trans (t.trans (add_zero _).symm)
      exact mH.2 (add_left_cancel hh)
    obtain ⟨f,f0,f1⟩:=extension dn mG.2 ne
    let E:=e.prodCongr f
    refine ⟨E,fun v=>and_congr (not_congr e.map_eq_zero_iff) (not_congr f.map_eq_zero_iff),?_⟩
    have qa:E (unit 2 0,(0:Plane))=(a,0):=Prod.ext e0 f.map_zero
    have qb:E (unit 2 1,(0:Plane))=(b,0):=Prod.ext e1 f.map_zero
    have qd:E (0,unit 2 0)=C0:=(Prod.ext e.map_zero f0).trans cc.symm
    have qg:E (unit 2 0,unit 2 1)=G:=Prod.ext (e0.trans fst) f1
    have qh:E (unit 2 1,unit 2 0+unit 2 1)=H0:=by
      apply Prod.ext
      · exact e1.trans snd
      · change f (unit 2 0+unit 2 1)=H0.2
        rw [map_add,f0,f1,←y]
        have zz:G.2+G.2=0:=by funext j; exact CharTwo.add_self_eq_zero _
        rw [add_comm,←add_assoc,zz,zero_add]
    unfold normalFrame
    simp only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply,LinearEquiv.coe_toEquiv,qa,qb,qd,qg,qh]
    have e':({(a,0),(b,0)}:Finset P)={A,B}:=by
      rcases aA with ea|ea <;> rcases bB with eb|eb
      · exact (ab (congrArg Prod.fst (ea.trans eb.symm))).elim
      · rw [ea,eb]
      · rw [ea,eb,Finset.pair_comm]
      · exact (ab (congrArg Prod.fst (ea.trans eb.symm))).elim
    rw [all,←e']
    ext p
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
    tauto
  rcases axis_pair_identification a b G.1 H0.1 an bn mG.1 mH.1 ab' x.symm with r|r
  · exact fit a b an bn ab' r.1 r.2 (Or.inl ca.symm) (Or.inr cb.symm)
  · exact fit b a bn an (Ne.symm ab') r.2 r.1 (Or.inr cb.symm) (Or.inl ca.symm)

theorem normal_form {S:Finset P} (H:Frame S) (high:(S.filter grid).card=2):
    ∃ E:P≃ₗ[F] P,PreservesBlocks E ∧ normalFrame.map E.toEquiv.toEmbedding=S :=by
  rcases cardinalities H high with b|b
  · exact framed H high b.1 b.2
  · let U:=S.map exchange.toEquiv.toEmbedding
    have fmap (p q:P→Prop) [DecidablePred p] [DecidablePred q]
        (law:∀ x,q (exchange x)↔p x):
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
    have q1:(U.filter firstAxis).card=2:=(fmap _ _ (fun _=>Iff.rfl)).trans b.2
    have q2:(U.filter secondAxis).card=1:=(fmap _ _ (fun _=>Iff.rfl)).trans b.1
    have g:PreservesBlocks exchange:=fun x=>and_comm
    have q3:(U.filter grid).card=2:=(fmap _ _ g).trans high
    obtain ⟨E,e,h⟩:=framed (frame_map H exchange) q3 q1 q2
    refine ⟨E.trans exchange.symm,fun x=>(g (exchange.symm (E x))).symm.trans (by rw [exchange.apply_symm_apply]; exact e x),?_⟩
    change normalFrame.map (E.toEquiv.toEmbedding.trans exchange.symm.toEquiv.toEmbedding)=S
    rw [←Finset.map_map,h]
    ext x
    simp

end Binary57.Chart.AxesFrame

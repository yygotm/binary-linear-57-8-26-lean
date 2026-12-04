import Binary57.NineAux24TriplesCounts

namespace Binary57.NineAux24
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic ExcessEvaluation
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000

theorem seven_inside_permute (wide:Bool) (p:Equiv.Perm (Fin 7))
    (a:Binary57.Cost.permute p (start7 wide)=start7 wide)
    (b:Binary57.Cost.permute p (end7 wide)=end7 wide) (x:Word 7):
    sevenInside wide (Binary57.Cost.permute p x)↔sevenInside wide x:=by
  have one:Binary57.Cost.permute p (1:Word 7)=1:=rfl
  have d:dot (Binary57.Cost.permute p x) 1=dot x 1:=by
    have r:=coordinate_permute_dot p x (1:Word 7)
    rwa [one] at r
  have a' := coordinate_permute_dot p (start7 wide) x
  have b' := coordinate_permute_dot p (end7 wide) x
  rw [a] at a'
  rw [b] at b'
  unfold sevenInside pattern7
  rw [d,a',b']

namespace CheckModel
variable {C:BinaryCode 57} {D:Chart C 6 2} {T:ExcessEvaluation D 7}
  {L:Submodule F (Word 6)} (H:CheckModel T L)

theorem relabel_of (p:Equiv.Perm (Fin 7))
    (invariant:∀ y,sevenInside H.wide (Binary57.Cost.permute p y)↔sevenInside H.wide y):
    ∃ K:CheckModel T L, K.wide=H.wide ∧ ∀ x:L,K.eval7 x=Binary57.Cost.permute p (H.eval7 x):=by
  obtain ⟨M,m⟩:=seven_transport_public p
  have e (x:Word 6):Binary57.Cost.permute p (evenSeven (M x))=evenSeven x:=congrFun m x
  let perm:=p.trans H.perm
  let E:=M.trans H.E
  have pat (x:Word 6):pattern7 H.wide (evenSeven (M x))↔pattern7 H.wide (evenSeven x):=by
    have z:=invariant (evenSeven (M x))
    rw [e] at z
    have e0 (y:Word 6):dot (evenSeven y) (1:Word 7)=0:=by
      have h:evenSeven y∈evenSeven.range:=⟨y,rfl⟩
      rw [evenSeven_range,LinearMap.mem_ker] at h
      exact h
    exact ⟨fun x' => (z.mpr ⟨e0 _,x'⟩).2,fun x'=>(z.mp ⟨e0 _,x'⟩).2⟩
  have v (x:Word 6): Binary57.Cost.permute perm (T.eval (E x))=evenSeven x:=by
    change Binary57.Cost.permute p (Binary57.Cost.permute H.perm (T.eval (H.E (M x))))=_
    rw [H.eval,e]
  have f (x:Word 6):D.qBase (E x)=paritySeven x+(if pattern7 H.wide (evenSeven x) then 0 else 1):=by
    change D.qBase (H.E (M x))=_
    rw [H.form,if_congr (pat x) rfl rfl]
    have w:wt (evenSeven (M x))=wt (evenSeven x):=(coordinate_permute_wt p _).symm.trans (congrArg wt (e x))
    rw [show paritySeven (M x)=paritySeven x from congrArg (fun c:ℕ=>((c/2:ℕ):F)) w]
  exact ⟨⟨H.wide,E,perm,v,fun x=>(H.inside (M x)).trans (pat x),f⟩,rfl,fun _=>rfl⟩

end CheckModel
end Binary57.NineAux24

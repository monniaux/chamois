Require Import Maps.
Require Import Lattice.
Require Import Coqlib.
Require Import Iteration.
Require Kildall.

Module Solver (NS: Kildall.NODE_SET) (L: SEMILATTICE).
  Module NodeMap := PMap.
  Definition node := positive.
  
  Record state :=
    mkstate
      { state_map : NodeMap.t L.t;
        state_unstable : NS.t }.

  Definition map_update (node : node) (update : L.t) (map : NodeMap.t L.t) :
    bool * NodeMap.t L.t :=
    let previous := NodeMap.get node map in
    let updated := L.lub previous update in 
    let changed := negb (L.beq previous updated) in
    (changed, if changed
              then NodeMap.set node updated map
              else map).

  Definition update_once (s : state) (node : node) (update : L.t): state :=
    let (changed, map') := map_update node update s.(state_map) in
    if changed
    then {| state_map := map';
            state_unstable := NS.add node s.(state_unstable) |}
    else s.

  Definition update_multiple (s0 : state)
             (updates : list (node * L.t)%type): state :=
    List.fold_left (fun s (update : (node * L.t)%type)  =>
                      let (node, v) := update in
                      update_once s node v) updates s0.

  Definition initialize := update_multiple
                             {| state_map := NodeMap.init L.bot ;
                                state_unstable := NS.empty |}.

  Section STEP.

    Variable f : node -> L.t -> list (node * L.t)%type.
    
    Definition step (s : state) : option state :=
      match NS.pick (state_unstable s) with
      | None => None
      | Some(node, unstable') =>
          Some (update_multiple {| state_map := s.(state_map);
                                  state_unstable := unstable' |}
                                (f node (NodeMap.get node s.(state_map))))
      end.

    Definition next_fixpoint :=
      PrimIter.iterate state state
        (fun s => match step s with
                  | None => inl s
                  | Some s' => inr s'
                  end).

    Variable initial :  list (node * L.t)%type.

    Definition solver := next_fixpoint (initialize initial).

  End STEP.
End Solver.

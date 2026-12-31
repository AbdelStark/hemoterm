namespace Hemoterm

inductive Body where
  | session
  | user
  | assistant
  | toolCall
  | approval
  | intent (id : Nat) (reverts : Option Nat)
  | commit (intent : Nat) (recovered : Bool)
  | abort (intent : Nat)
  | toolResult
  | head (to : Nat)
  | fork (to : Nat)
  | ext
  | checkpoint
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def Body.isNode : Body → Bool
  | .head _ | .fork _ | .ext | .checkpoint => false
  | _ => true

structure Record where
  parent : Option Nat
  body : Body
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

structure Log where
  records : List Record
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

def Log.length (log : Log) : Nat :=
  log.records.length

instance : GetElem Log Nat Record (fun log i => i < log.length) where
  getElem log i h := log.records[i]

instance : GetElem? Log Nat Record (fun log i => i < log.length) where
  getElem? log i := log.records[i]?

def Log.empty : Log :=
  { records := [] }

def Log.WF (log : Log) : Prop :=
  ∀ (i : Nat) (record : Record), log[i]? = some record →
    ∀ parent, record.parent = some parent → parent < i

def nodeAt (log : Log) (i : Nat) : Bool :=
  match log[i]? with
  | some record => record.body.isNode
  | none => false

def updateHead (log : Log) (id : Nat) (head : Option Nat) (record : Record) : Option Nat :=
  match record.body with
  | .head to | .fork to =>
    if to < id && nodeAt log to then some to else head
  | body => if body.isNode then some id else head

def scanRecords (log : Log) : List Record → Nat → Option Nat → Option Nat
  | [], _, head => head
  | record :: rest, id, head =>
    scanRecords log rest (id + 1) (updateHead log id head record)

def Log.head (log : Log) : Option Nat :=
  scanRecords log log.records 0 none

def Log.append (log : Log) (record : Record) : Log :=
  { records := log.records ++ [{ record with parent := log.head }] }

def Log.fork (log : Log) (to : Nat) : Log :=
  log.append { parent := none, body := .fork to }

def chain (log : Log) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
    match log[i]? with
    | none => []
    | some record =>
      i :: match record.parent with
        | none => []
        | some parent => chain log fuel parent

def Log.path (log : Log) (i : Nat) : List Nat :=
  chain log (i + 1) i

def intentReverts (log : Log) (intent : Nat) : Option (Option Nat) :=
  log.records.findSome? fun record =>
    match record.body with
    | .intent id reverts => if id = intent then some reverts else none
    | _ => none

/-- A commit closes an earlier intent. One that names a later record closes nothing. -/
def commitIntent (log : Log) (i : Nat) : Option Nat :=
  match log[i]? with
  | some { body := .commit intent _, .. } => if intent < i then some intent else none
  | _ => none

def revertedOnPath (log : Log) (path : List Nat) (intent : Nat) : Bool :=
  path.any fun i =>
    match commitIntent log i with
    | none => false
    | some other =>
      match intentReverts log other with
      | some (some target) => target = intent
      | _ => false

def undoFromPath (log : Log) (path : List Nat) : List Nat → Option Nat
  | [] => none
  | i :: rest =>
    match commitIntent log i with
    | none => undoFromPath log path rest
    | some intent =>
      match intentReverts log intent with
      | some (some _) => undoFromPath log path rest
      | some none =>
        if revertedOnPath log path intent then undoFromPath log path rest
        else some i
      | none => undoFromPath log path rest

def Log.undo_target (log : Log) : Option Nat :=
  match log.head with
  | none => none
  | some head =>
    let path := log.path head
    undoFromPath log path path

def sessionRec : Record := { parent := none, body := .session }
def userRec : Record := { parent := none, body := .user }
def assistantRec : Record := { parent := none, body := .assistant }

def rootLog : Log :=
  Log.empty.append sessionRec |>.append userRec |>.append assistantRec

#guard rootLog.length = 3
#guard rootLog.head = some 2
#guard rootLog.path 2 = [2, 1, 0]
#guard rootLog[1]? = some { parent := some 0, body := .user }
#guard (rootLog.fork 0).head = some 0
#guard (rootLog.fork 0).path 2 = [2, 1, 0]
#guard (rootLog.fork 0).path 0 = [0]
#guard (rootLog.fork 2).head = some 2
#guard (rootLog.fork 2).path 2 = [2, 1, 0]
#guard
  let moved := rootLog.append { parent := none, body := .head 0 }
    |>.append { parent := none, body := .head 1 }
  moved.head = some 1 && moved.path 2 = [2, 1, 0] && moved.path 1 = [1, 0]
#guard
  let logged :=
    rootLog.append { parent := none, body := .intent 1 none }
      |>.append { parent := none, body := .commit 1 false }
  logged.undo_target = some 4
#guard
  let undone :=
    rootLog.append { parent := none, body := .intent 1 none }
      |>.append { parent := none, body := .commit 1 false }
      |>.append { parent := none, body := .intent 2 (some 1) }
      |>.append { parent := none, body := .commit 2 false }
  undone.undo_target = none
#guard
  let early :=
    rootLog.append { parent := none, body := .intent 3 none }
      |>.append { parent := none, body := .commit 3 false }
      |>.append { parent := none, body := .commit 6 false }
      |>.append { parent := none, body := .intent 6 (some 3) }
  early.undo_target = some 4

end Hemoterm

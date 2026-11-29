import PEqualNP.Defs

namespace Plane7290Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def circuit : Circuit :=
  ⟨[⟨.or, [13, 17]⟩,
    ⟨.or, [26, 23]⟩,
    ⟨.or, [27, 25]⟩,
    ⟨.and, [0, 28]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [30, 18]⟩,
    ⟨.or, [31, 24]⟩,
    ⟨.and, [1, 32]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [34, 19]⟩,
    ⟨.or, [35, 25]⟩,
    ⟨.and, [2, 36]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [38, 16]⟩,
    ⟨.or, [39, 20]⟩,
    ⟨.and, [3, 40]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [42, 17]⟩,
    ⟨.or, [43, 21]⟩,
    ⟨.and, [4, 44]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [46, 18]⟩,
    ⟨.or, [47, 22]⟩,
    ⟨.and, [5, 48]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [50, 19]⟩,
    ⟨.or, [51, 23]⟩,
    ⟨.and, [6, 52]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [54, 20]⟩,
    ⟨.or, [55, 24]⟩,
    ⟨.and, [7, 56]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [58, 21]⟩,
    ⟨.or, [59, 25]⟩,
    ⟨.and, [8, 60]⟩,
    ⟨.or, [13, 19]⟩,
    ⟨.or, [62, 21]⟩,
    ⟨.or, [63, 22]⟩,
    ⟨.and, [9, 64]⟩,
    ⟨.or, [14, 20]⟩,
    ⟨.or, [66, 22]⟩,
    ⟨.or, [67, 23]⟩,
    ⟨.and, [10, 68]⟩,
    ⟨.or, [15, 21]⟩,
    ⟨.or, [70, 23]⟩,
    ⟨.or, [71, 24]⟩,
    ⟨.and, [11, 72]⟩,
    ⟨.or, [16, 22]⟩,
    ⟨.or, [74, 24]⟩,
    ⟨.or, [75, 25]⟩,
    ⟨.and, [12, 76]⟩,
    ⟨.or, [29, 33]⟩,
    ⟨.or, [78, 37]⟩,
    ⟨.or, [79, 41]⟩,
    ⟨.or, [80, 45]⟩,
    ⟨.or, [81, 49]⟩,
    ⟨.or, [53, 57]⟩,
    ⟨.or, [83, 61]⟩,
    ⟨.or, [84, 65]⟩,
    ⟨.or, [85, 69]⟩,
    ⟨.or, [86, 73]⟩,
    ⟨.or, [87, 77]⟩], 82⟩

def allowed (g : Gate) : Bool :=
  match g.op with
  | .and | .or => decide (g.inputs.length ≤ 2)
  | _ => false

theorem legal : Monotone2 circuit := by
  have h : circuit.gates.all allowed = true := by decide
  intro g hg
  have ok := List.all_eq_true.mp h g hg
  rcases g with ⟨op, inputs⟩
  cases op <;> simp_all [allowed]

theorem backwards : ReadsBack 26 circuit := by
  unfold ReadsBack
  decide

theorem size : circuit.size = 63 := by decide

def inputs (a b c d : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => decide (x = a ∨ x = b)) ++
  (List.ofFn fun x : Fin 13 => decide (x = c ∨ x = d))

def wire (w : ℕ) (a b c d : Fin 13) : Bool :=
  (circuit.wires (inputs a b c d)).getD w false

def differences : Finset (Fin 13) := {0, 1, 3, 9}

def incidence (a b c d : Fin 13) : Bool :=
  decide (a - c ∈ differences ∨ a - d ∈ differences ∨
    b - c ∈ differences ∨ b - d ∈ differences)

def leftWire : ℕ := 82
def rightWire : ℕ := 88


def step (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map (fun i => xs.getD i false))]

theorem foldVerified (gs : List Gate) (s : Nat → List Bool)
    (h : ∀ j : Fin gs.length, step (s j.val) (gs.get j) = s (j.val+1)) :
    gs.foldl step (s 0) = s gs.length := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have h0 := h ⟨0, Nat.succ_pos _⟩
    change step (s 0) g = s 1 at h0
    rw [List.foldl_cons, h0]
    exact ih (fun i => s (i+1)) (fun j => h j.succ)

def v0 (a b c d : Fin 13) : Bool := decide ((0 : Fin 13) = a ∨ (0 : Fin 13) = b)
def v1 (a b c d : Fin 13) : Bool := decide ((1 : Fin 13) = a ∨ (1 : Fin 13) = b)
def v2 (a b c d : Fin 13) : Bool := decide ((2 : Fin 13) = a ∨ (2 : Fin 13) = b)
def v3 (a b c d : Fin 13) : Bool := decide ((3 : Fin 13) = a ∨ (3 : Fin 13) = b)
def v4 (a b c d : Fin 13) : Bool := decide ((4 : Fin 13) = a ∨ (4 : Fin 13) = b)
def v5 (a b c d : Fin 13) : Bool := decide ((5 : Fin 13) = a ∨ (5 : Fin 13) = b)
def v6 (a b c d : Fin 13) : Bool := decide ((6 : Fin 13) = a ∨ (6 : Fin 13) = b)
def v7 (a b c d : Fin 13) : Bool := decide ((7 : Fin 13) = a ∨ (7 : Fin 13) = b)
def v8 (a b c d : Fin 13) : Bool := decide ((8 : Fin 13) = a ∨ (8 : Fin 13) = b)
def v9 (a b c d : Fin 13) : Bool := decide ((9 : Fin 13) = a ∨ (9 : Fin 13) = b)
def v10 (a b c d : Fin 13) : Bool := decide ((10 : Fin 13) = a ∨ (10 : Fin 13) = b)
def v11 (a b c d : Fin 13) : Bool := decide ((11 : Fin 13) = a ∨ (11 : Fin 13) = b)
def v12 (a b c d : Fin 13) : Bool := decide ((12 : Fin 13) = a ∨ (12 : Fin 13) = b)
def v13 (a b c d : Fin 13) : Bool := decide ((0 : Fin 13) = c ∨ (0 : Fin 13) = d)
def v14 (a b c d : Fin 13) : Bool := decide ((1 : Fin 13) = c ∨ (1 : Fin 13) = d)
def v15 (a b c d : Fin 13) : Bool := decide ((2 : Fin 13) = c ∨ (2 : Fin 13) = d)
def v16 (a b c d : Fin 13) : Bool := decide ((3 : Fin 13) = c ∨ (3 : Fin 13) = d)
def v17 (a b c d : Fin 13) : Bool := decide ((4 : Fin 13) = c ∨ (4 : Fin 13) = d)
def v18 (a b c d : Fin 13) : Bool := decide ((5 : Fin 13) = c ∨ (5 : Fin 13) = d)
def v19 (a b c d : Fin 13) : Bool := decide ((6 : Fin 13) = c ∨ (6 : Fin 13) = d)
def v20 (a b c d : Fin 13) : Bool := decide ((7 : Fin 13) = c ∨ (7 : Fin 13) = d)
def v21 (a b c d : Fin 13) : Bool := decide ((8 : Fin 13) = c ∨ (8 : Fin 13) = d)
def v22 (a b c d : Fin 13) : Bool := decide ((9 : Fin 13) = c ∨ (9 : Fin 13) = d)
def v23 (a b c d : Fin 13) : Bool := decide ((10 : Fin 13) = c ∨ (10 : Fin 13) = d)
def v24 (a b c d : Fin 13) : Bool := decide ((11 : Fin 13) = c ∨ (11 : Fin 13) = d)
def v25 (a b c d : Fin 13) : Bool := decide ((12 : Fin 13) = c ∨ (12 : Fin 13) = d)
def v26 (a b c d : Fin 13) : Bool := GateOp.or.eval [v13 a b c d, v17 a b c d]
def v27 (a b c d : Fin 13) : Bool := GateOp.or.eval [v26 a b c d, v23 a b c d]
def v28 (a b c d : Fin 13) : Bool := GateOp.or.eval [v27 a b c d, v25 a b c d]
def v29 (a b c d : Fin 13) : Bool := GateOp.and.eval [v0 a b c d, v28 a b c d]
def v30 (a b c d : Fin 13) : Bool := GateOp.or.eval [v13 a b c d, v14 a b c d]
def v31 (a b c d : Fin 13) : Bool := GateOp.or.eval [v30 a b c d, v18 a b c d]
def v32 (a b c d : Fin 13) : Bool := GateOp.or.eval [v31 a b c d, v24 a b c d]
def v33 (a b c d : Fin 13) : Bool := GateOp.and.eval [v1 a b c d, v32 a b c d]
def v34 (a b c d : Fin 13) : Bool := GateOp.or.eval [v14 a b c d, v15 a b c d]
def v35 (a b c d : Fin 13) : Bool := GateOp.or.eval [v34 a b c d, v19 a b c d]
def v36 (a b c d : Fin 13) : Bool := GateOp.or.eval [v35 a b c d, v25 a b c d]
def v37 (a b c d : Fin 13) : Bool := GateOp.and.eval [v2 a b c d, v36 a b c d]
def v38 (a b c d : Fin 13) : Bool := GateOp.or.eval [v13 a b c d, v15 a b c d]
def v39 (a b c d : Fin 13) : Bool := GateOp.or.eval [v38 a b c d, v16 a b c d]
def v40 (a b c d : Fin 13) : Bool := GateOp.or.eval [v39 a b c d, v20 a b c d]
def v41 (a b c d : Fin 13) : Bool := GateOp.and.eval [v3 a b c d, v40 a b c d]
def v42 (a b c d : Fin 13) : Bool := GateOp.or.eval [v14 a b c d, v16 a b c d]
def v43 (a b c d : Fin 13) : Bool := GateOp.or.eval [v42 a b c d, v17 a b c d]
def v44 (a b c d : Fin 13) : Bool := GateOp.or.eval [v43 a b c d, v21 a b c d]
def v45 (a b c d : Fin 13) : Bool := GateOp.and.eval [v4 a b c d, v44 a b c d]
def v46 (a b c d : Fin 13) : Bool := GateOp.or.eval [v15 a b c d, v17 a b c d]
def v47 (a b c d : Fin 13) : Bool := GateOp.or.eval [v46 a b c d, v18 a b c d]
def v48 (a b c d : Fin 13) : Bool := GateOp.or.eval [v47 a b c d, v22 a b c d]
def v49 (a b c d : Fin 13) : Bool := GateOp.and.eval [v5 a b c d, v48 a b c d]
def v50 (a b c d : Fin 13) : Bool := GateOp.or.eval [v16 a b c d, v18 a b c d]
def v51 (a b c d : Fin 13) : Bool := GateOp.or.eval [v50 a b c d, v19 a b c d]
def v52 (a b c d : Fin 13) : Bool := GateOp.or.eval [v51 a b c d, v23 a b c d]
def v53 (a b c d : Fin 13) : Bool := GateOp.and.eval [v6 a b c d, v52 a b c d]
def v54 (a b c d : Fin 13) : Bool := GateOp.or.eval [v17 a b c d, v19 a b c d]
def v55 (a b c d : Fin 13) : Bool := GateOp.or.eval [v54 a b c d, v20 a b c d]
def v56 (a b c d : Fin 13) : Bool := GateOp.or.eval [v55 a b c d, v24 a b c d]
def v57 (a b c d : Fin 13) : Bool := GateOp.and.eval [v7 a b c d, v56 a b c d]
def v58 (a b c d : Fin 13) : Bool := GateOp.or.eval [v18 a b c d, v20 a b c d]
def v59 (a b c d : Fin 13) : Bool := GateOp.or.eval [v58 a b c d, v21 a b c d]
def v60 (a b c d : Fin 13) : Bool := GateOp.or.eval [v59 a b c d, v25 a b c d]
def v61 (a b c d : Fin 13) : Bool := GateOp.and.eval [v8 a b c d, v60 a b c d]
def v62 (a b c d : Fin 13) : Bool := GateOp.or.eval [v13 a b c d, v19 a b c d]
def v63 (a b c d : Fin 13) : Bool := GateOp.or.eval [v62 a b c d, v21 a b c d]
def v64 (a b c d : Fin 13) : Bool := GateOp.or.eval [v63 a b c d, v22 a b c d]
def v65 (a b c d : Fin 13) : Bool := GateOp.and.eval [v9 a b c d, v64 a b c d]
def v66 (a b c d : Fin 13) : Bool := GateOp.or.eval [v14 a b c d, v20 a b c d]
def v67 (a b c d : Fin 13) : Bool := GateOp.or.eval [v66 a b c d, v22 a b c d]
def v68 (a b c d : Fin 13) : Bool := GateOp.or.eval [v67 a b c d, v23 a b c d]
def v69 (a b c d : Fin 13) : Bool := GateOp.and.eval [v10 a b c d, v68 a b c d]
def v70 (a b c d : Fin 13) : Bool := GateOp.or.eval [v15 a b c d, v21 a b c d]
def v71 (a b c d : Fin 13) : Bool := GateOp.or.eval [v70 a b c d, v23 a b c d]
def v72 (a b c d : Fin 13) : Bool := GateOp.or.eval [v71 a b c d, v24 a b c d]
def v73 (a b c d : Fin 13) : Bool := GateOp.and.eval [v11 a b c d, v72 a b c d]
def v74 (a b c d : Fin 13) : Bool := GateOp.or.eval [v16 a b c d, v22 a b c d]
def v75 (a b c d : Fin 13) : Bool := GateOp.or.eval [v74 a b c d, v24 a b c d]
def v76 (a b c d : Fin 13) : Bool := GateOp.or.eval [v75 a b c d, v25 a b c d]
def v77 (a b c d : Fin 13) : Bool := GateOp.and.eval [v12 a b c d, v76 a b c d]
def v78 (a b c d : Fin 13) : Bool := GateOp.or.eval [v29 a b c d, v33 a b c d]
def v79 (a b c d : Fin 13) : Bool := GateOp.or.eval [v78 a b c d, v37 a b c d]
def v80 (a b c d : Fin 13) : Bool := GateOp.or.eval [v79 a b c d, v41 a b c d]
def v81 (a b c d : Fin 13) : Bool := GateOp.or.eval [v80 a b c d, v45 a b c d]
def v82 (a b c d : Fin 13) : Bool := GateOp.or.eval [v81 a b c d, v49 a b c d]
def v83 (a b c d : Fin 13) : Bool := GateOp.or.eval [v53 a b c d, v57 a b c d]
def v84 (a b c d : Fin 13) : Bool := GateOp.or.eval [v83 a b c d, v61 a b c d]
def v85 (a b c d : Fin 13) : Bool := GateOp.or.eval [v84 a b c d, v65 a b c d]
def v86 (a b c d : Fin 13) : Bool := GateOp.or.eval [v85 a b c d, v69 a b c d]
def v87 (a b c d : Fin 13) : Bool := GateOp.or.eval [v86 a b c d, v73 a b c d]
def v88 (a b c d : Fin 13) : Bool := GateOp.or.eval [v87 a b c d, v77 a b c d]

def stage (a b c d : Fin 13) (t : Nat) : List Bool :=
  ([v0 a b c d,
    v1 a b c d,
    v2 a b c d,
    v3 a b c d,
    v4 a b c d,
    v5 a b c d,
    v6 a b c d,
    v7 a b c d,
    v8 a b c d,
    v9 a b c d,
    v10 a b c d,
    v11 a b c d,
    v12 a b c d,
    v13 a b c d,
    v14 a b c d,
    v15 a b c d,
    v16 a b c d,
    v17 a b c d,
    v18 a b c d,
    v19 a b c d,
    v20 a b c d,
    v21 a b c d,
    v22 a b c d,
    v23 a b c d,
    v24 a b c d,
    v25 a b c d,
    v26 a b c d,
    v27 a b c d,
    v28 a b c d,
    v29 a b c d,
    v30 a b c d,
    v31 a b c d,
    v32 a b c d,
    v33 a b c d,
    v34 a b c d,
    v35 a b c d,
    v36 a b c d,
    v37 a b c d,
    v38 a b c d,
    v39 a b c d,
    v40 a b c d,
    v41 a b c d,
    v42 a b c d,
    v43 a b c d,
    v44 a b c d,
    v45 a b c d,
    v46 a b c d,
    v47 a b c d,
    v48 a b c d,
    v49 a b c d,
    v50 a b c d,
    v51 a b c d,
    v52 a b c d,
    v53 a b c d,
    v54 a b c d,
    v55 a b c d,
    v56 a b c d,
    v57 a b c d,
    v58 a b c d,
    v59 a b c d,
    v60 a b c d,
    v61 a b c d,
    v62 a b c d,
    v63 a b c d,
    v64 a b c d,
    v65 a b c d,
    v66 a b c d,
    v67 a b c d,
    v68 a b c d,
    v69 a b c d,
    v70 a b c d,
    v71 a b c d,
    v72 a b c d,
    v73 a b c d,
    v74 a b c d,
    v75 a b c d,
    v76 a b c d,
    v77 a b c d,
    v78 a b c d,
    v79 a b c d,
    v80 a b c d,
    v81 a b c d,
    v82 a b c d,
    v83 a b c d,
    v84 a b c d,
    v85 a b c d,
    v86 a b c d,
    v87 a b c d,
    v88 a b c d] : List Bool).take (26 + t)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem stageStep (a b c d : Fin 13) :
    ∀ j : Fin circuit.gates.length,
      step (stage a b c d j.val) (circuit.gates.get j) = stage a b c d (j.val+1) := by
  intro j
  change Fin 63 at j
  fin_cases j <;> rfl

theorem wireTable (a b c d : Fin 13) :
    circuit.wires (inputs a b c d) = stage a b c d 63 := by
  exact foldVerified circuit.gates (stage a b c d) (stageStep a b c d)

def leftFormula := v82
theorem leftSpec (a b c d : Fin 13) : wire leftWire a b c d = leftFormula a b c d := by
  unfold wire
  rw [wireTable]
  rfl
def rightFormula := v88
theorem rightSpec (a b c d : Fin 13) : wire rightWire a b c d = rightFormula a b c d := by
  unfold wire
  rw [wireTable]
  rfl

private theorem t_0_0 : ∀ c d : Fin 13, (leftFormula 0 0 c d || rightFormula 0 0 c d) = incidence 0 0 c d := by decide +kernel
private theorem t_0_1 : ∀ c d : Fin 13, (leftFormula 0 1 c d || rightFormula 0 1 c d) = incidence 0 1 c d := by decide +kernel
private theorem t_0_2 : ∀ c d : Fin 13, (leftFormula 0 2 c d || rightFormula 0 2 c d) = incidence 0 2 c d := by decide +kernel
private theorem t_0_3 : ∀ c d : Fin 13, (leftFormula 0 3 c d || rightFormula 0 3 c d) = incidence 0 3 c d := by decide +kernel
private theorem t_0_4 : ∀ c d : Fin 13, (leftFormula 0 4 c d || rightFormula 0 4 c d) = incidence 0 4 c d := by decide +kernel
private theorem t_0_5 : ∀ c d : Fin 13, (leftFormula 0 5 c d || rightFormula 0 5 c d) = incidence 0 5 c d := by decide +kernel
private theorem t_0_6 : ∀ c d : Fin 13, (leftFormula 0 6 c d || rightFormula 0 6 c d) = incidence 0 6 c d := by decide +kernel
private theorem t_0_7 : ∀ c d : Fin 13, (leftFormula 0 7 c d || rightFormula 0 7 c d) = incidence 0 7 c d := by decide +kernel
private theorem t_0_8 : ∀ c d : Fin 13, (leftFormula 0 8 c d || rightFormula 0 8 c d) = incidence 0 8 c d := by decide +kernel
private theorem t_0_9 : ∀ c d : Fin 13, (leftFormula 0 9 c d || rightFormula 0 9 c d) = incidence 0 9 c d := by decide +kernel
private theorem t_0_10 : ∀ c d : Fin 13, (leftFormula 0 10 c d || rightFormula 0 10 c d) = incidence 0 10 c d := by decide +kernel
private theorem t_0_11 : ∀ c d : Fin 13, (leftFormula 0 11 c d || rightFormula 0 11 c d) = incidence 0 11 c d := by decide +kernel
private theorem t_0_12 : ∀ c d : Fin 13, (leftFormula 0 12 c d || rightFormula 0 12 c d) = incidence 0 12 c d := by decide +kernel
private theorem t_0 : ∀ b c d : Fin 13, (leftFormula 0 b c d || rightFormula 0 b c d) = incidence 0 b c d := by
  intro b
  fin_cases b
  · exact t_0_0
  · exact t_0_1
  · exact t_0_2
  · exact t_0_3
  · exact t_0_4
  · exact t_0_5
  · exact t_0_6
  · exact t_0_7
  · exact t_0_8
  · exact t_0_9
  · exact t_0_10
  · exact t_0_11
  · exact t_0_12
private theorem t_1_0 : ∀ c d : Fin 13, (leftFormula 1 0 c d || rightFormula 1 0 c d) = incidence 1 0 c d := by decide +kernel
private theorem t_1_1 : ∀ c d : Fin 13, (leftFormula 1 1 c d || rightFormula 1 1 c d) = incidence 1 1 c d := by decide +kernel
private theorem t_1_2 : ∀ c d : Fin 13, (leftFormula 1 2 c d || rightFormula 1 2 c d) = incidence 1 2 c d := by decide +kernel
private theorem t_1_3 : ∀ c d : Fin 13, (leftFormula 1 3 c d || rightFormula 1 3 c d) = incidence 1 3 c d := by decide +kernel
private theorem t_1_4 : ∀ c d : Fin 13, (leftFormula 1 4 c d || rightFormula 1 4 c d) = incidence 1 4 c d := by decide +kernel
private theorem t_1_5 : ∀ c d : Fin 13, (leftFormula 1 5 c d || rightFormula 1 5 c d) = incidence 1 5 c d := by decide +kernel
private theorem t_1_6 : ∀ c d : Fin 13, (leftFormula 1 6 c d || rightFormula 1 6 c d) = incidence 1 6 c d := by decide +kernel
private theorem t_1_7 : ∀ c d : Fin 13, (leftFormula 1 7 c d || rightFormula 1 7 c d) = incidence 1 7 c d := by decide +kernel
private theorem t_1_8 : ∀ c d : Fin 13, (leftFormula 1 8 c d || rightFormula 1 8 c d) = incidence 1 8 c d := by decide +kernel
private theorem t_1_9 : ∀ c d : Fin 13, (leftFormula 1 9 c d || rightFormula 1 9 c d) = incidence 1 9 c d := by decide +kernel
private theorem t_1_10 : ∀ c d : Fin 13, (leftFormula 1 10 c d || rightFormula 1 10 c d) = incidence 1 10 c d := by decide +kernel
private theorem t_1_11 : ∀ c d : Fin 13, (leftFormula 1 11 c d || rightFormula 1 11 c d) = incidence 1 11 c d := by decide +kernel
private theorem t_1_12 : ∀ c d : Fin 13, (leftFormula 1 12 c d || rightFormula 1 12 c d) = incidence 1 12 c d := by decide +kernel
private theorem t_1 : ∀ b c d : Fin 13, (leftFormula 1 b c d || rightFormula 1 b c d) = incidence 1 b c d := by
  intro b
  fin_cases b
  · exact t_1_0
  · exact t_1_1
  · exact t_1_2
  · exact t_1_3
  · exact t_1_4
  · exact t_1_5
  · exact t_1_6
  · exact t_1_7
  · exact t_1_8
  · exact t_1_9
  · exact t_1_10
  · exact t_1_11
  · exact t_1_12
private theorem t_2_0 : ∀ c d : Fin 13, (leftFormula 2 0 c d || rightFormula 2 0 c d) = incidence 2 0 c d := by decide +kernel
private theorem t_2_1 : ∀ c d : Fin 13, (leftFormula 2 1 c d || rightFormula 2 1 c d) = incidence 2 1 c d := by decide +kernel
private theorem t_2_2 : ∀ c d : Fin 13, (leftFormula 2 2 c d || rightFormula 2 2 c d) = incidence 2 2 c d := by decide +kernel
private theorem t_2_3 : ∀ c d : Fin 13, (leftFormula 2 3 c d || rightFormula 2 3 c d) = incidence 2 3 c d := by decide +kernel
private theorem t_2_4 : ∀ c d : Fin 13, (leftFormula 2 4 c d || rightFormula 2 4 c d) = incidence 2 4 c d := by decide +kernel
private theorem t_2_5 : ∀ c d : Fin 13, (leftFormula 2 5 c d || rightFormula 2 5 c d) = incidence 2 5 c d := by decide +kernel
private theorem t_2_6 : ∀ c d : Fin 13, (leftFormula 2 6 c d || rightFormula 2 6 c d) = incidence 2 6 c d := by decide +kernel
private theorem t_2_7 : ∀ c d : Fin 13, (leftFormula 2 7 c d || rightFormula 2 7 c d) = incidence 2 7 c d := by decide +kernel
private theorem t_2_8 : ∀ c d : Fin 13, (leftFormula 2 8 c d || rightFormula 2 8 c d) = incidence 2 8 c d := by decide +kernel
private theorem t_2_9 : ∀ c d : Fin 13, (leftFormula 2 9 c d || rightFormula 2 9 c d) = incidence 2 9 c d := by decide +kernel
private theorem t_2_10 : ∀ c d : Fin 13, (leftFormula 2 10 c d || rightFormula 2 10 c d) = incidence 2 10 c d := by decide +kernel
private theorem t_2_11 : ∀ c d : Fin 13, (leftFormula 2 11 c d || rightFormula 2 11 c d) = incidence 2 11 c d := by decide +kernel
private theorem t_2_12 : ∀ c d : Fin 13, (leftFormula 2 12 c d || rightFormula 2 12 c d) = incidence 2 12 c d := by decide +kernel
private theorem t_2 : ∀ b c d : Fin 13, (leftFormula 2 b c d || rightFormula 2 b c d) = incidence 2 b c d := by
  intro b
  fin_cases b
  · exact t_2_0
  · exact t_2_1
  · exact t_2_2
  · exact t_2_3
  · exact t_2_4
  · exact t_2_5
  · exact t_2_6
  · exact t_2_7
  · exact t_2_8
  · exact t_2_9
  · exact t_2_10
  · exact t_2_11
  · exact t_2_12
private theorem t_3_0 : ∀ c d : Fin 13, (leftFormula 3 0 c d || rightFormula 3 0 c d) = incidence 3 0 c d := by decide +kernel
private theorem t_3_1 : ∀ c d : Fin 13, (leftFormula 3 1 c d || rightFormula 3 1 c d) = incidence 3 1 c d := by decide +kernel
private theorem t_3_2 : ∀ c d : Fin 13, (leftFormula 3 2 c d || rightFormula 3 2 c d) = incidence 3 2 c d := by decide +kernel
private theorem t_3_3 : ∀ c d : Fin 13, (leftFormula 3 3 c d || rightFormula 3 3 c d) = incidence 3 3 c d := by decide +kernel
private theorem t_3_4 : ∀ c d : Fin 13, (leftFormula 3 4 c d || rightFormula 3 4 c d) = incidence 3 4 c d := by decide +kernel
private theorem t_3_5 : ∀ c d : Fin 13, (leftFormula 3 5 c d || rightFormula 3 5 c d) = incidence 3 5 c d := by decide +kernel
private theorem t_3_6 : ∀ c d : Fin 13, (leftFormula 3 6 c d || rightFormula 3 6 c d) = incidence 3 6 c d := by decide +kernel
private theorem t_3_7 : ∀ c d : Fin 13, (leftFormula 3 7 c d || rightFormula 3 7 c d) = incidence 3 7 c d := by decide +kernel
private theorem t_3_8 : ∀ c d : Fin 13, (leftFormula 3 8 c d || rightFormula 3 8 c d) = incidence 3 8 c d := by decide +kernel
private theorem t_3_9 : ∀ c d : Fin 13, (leftFormula 3 9 c d || rightFormula 3 9 c d) = incidence 3 9 c d := by decide +kernel
private theorem t_3_10 : ∀ c d : Fin 13, (leftFormula 3 10 c d || rightFormula 3 10 c d) = incidence 3 10 c d := by decide +kernel
private theorem t_3_11 : ∀ c d : Fin 13, (leftFormula 3 11 c d || rightFormula 3 11 c d) = incidence 3 11 c d := by decide +kernel
private theorem t_3_12 : ∀ c d : Fin 13, (leftFormula 3 12 c d || rightFormula 3 12 c d) = incidence 3 12 c d := by decide +kernel
private theorem t_3 : ∀ b c d : Fin 13, (leftFormula 3 b c d || rightFormula 3 b c d) = incidence 3 b c d := by
  intro b
  fin_cases b
  · exact t_3_0
  · exact t_3_1
  · exact t_3_2
  · exact t_3_3
  · exact t_3_4
  · exact t_3_5
  · exact t_3_6
  · exact t_3_7
  · exact t_3_8
  · exact t_3_9
  · exact t_3_10
  · exact t_3_11
  · exact t_3_12
private theorem t_4_0 : ∀ c d : Fin 13, (leftFormula 4 0 c d || rightFormula 4 0 c d) = incidence 4 0 c d := by decide +kernel
private theorem t_4_1 : ∀ c d : Fin 13, (leftFormula 4 1 c d || rightFormula 4 1 c d) = incidence 4 1 c d := by decide +kernel
private theorem t_4_2 : ∀ c d : Fin 13, (leftFormula 4 2 c d || rightFormula 4 2 c d) = incidence 4 2 c d := by decide +kernel
private theorem t_4_3 : ∀ c d : Fin 13, (leftFormula 4 3 c d || rightFormula 4 3 c d) = incidence 4 3 c d := by decide +kernel
private theorem t_4_4 : ∀ c d : Fin 13, (leftFormula 4 4 c d || rightFormula 4 4 c d) = incidence 4 4 c d := by decide +kernel
private theorem t_4_5 : ∀ c d : Fin 13, (leftFormula 4 5 c d || rightFormula 4 5 c d) = incidence 4 5 c d := by decide +kernel
private theorem t_4_6 : ∀ c d : Fin 13, (leftFormula 4 6 c d || rightFormula 4 6 c d) = incidence 4 6 c d := by decide +kernel
private theorem t_4_7 : ∀ c d : Fin 13, (leftFormula 4 7 c d || rightFormula 4 7 c d) = incidence 4 7 c d := by decide +kernel
private theorem t_4_8 : ∀ c d : Fin 13, (leftFormula 4 8 c d || rightFormula 4 8 c d) = incidence 4 8 c d := by decide +kernel
private theorem t_4_9 : ∀ c d : Fin 13, (leftFormula 4 9 c d || rightFormula 4 9 c d) = incidence 4 9 c d := by decide +kernel
private theorem t_4_10 : ∀ c d : Fin 13, (leftFormula 4 10 c d || rightFormula 4 10 c d) = incidence 4 10 c d := by decide +kernel
private theorem t_4_11 : ∀ c d : Fin 13, (leftFormula 4 11 c d || rightFormula 4 11 c d) = incidence 4 11 c d := by decide +kernel
private theorem t_4_12 : ∀ c d : Fin 13, (leftFormula 4 12 c d || rightFormula 4 12 c d) = incidence 4 12 c d := by decide +kernel
private theorem t_4 : ∀ b c d : Fin 13, (leftFormula 4 b c d || rightFormula 4 b c d) = incidence 4 b c d := by
  intro b
  fin_cases b
  · exact t_4_0
  · exact t_4_1
  · exact t_4_2
  · exact t_4_3
  · exact t_4_4
  · exact t_4_5
  · exact t_4_6
  · exact t_4_7
  · exact t_4_8
  · exact t_4_9
  · exact t_4_10
  · exact t_4_11
  · exact t_4_12
private theorem t_5_0 : ∀ c d : Fin 13, (leftFormula 5 0 c d || rightFormula 5 0 c d) = incidence 5 0 c d := by decide +kernel
private theorem t_5_1 : ∀ c d : Fin 13, (leftFormula 5 1 c d || rightFormula 5 1 c d) = incidence 5 1 c d := by decide +kernel
private theorem t_5_2 : ∀ c d : Fin 13, (leftFormula 5 2 c d || rightFormula 5 2 c d) = incidence 5 2 c d := by decide +kernel
private theorem t_5_3 : ∀ c d : Fin 13, (leftFormula 5 3 c d || rightFormula 5 3 c d) = incidence 5 3 c d := by decide +kernel
private theorem t_5_4 : ∀ c d : Fin 13, (leftFormula 5 4 c d || rightFormula 5 4 c d) = incidence 5 4 c d := by decide +kernel
private theorem t_5_5 : ∀ c d : Fin 13, (leftFormula 5 5 c d || rightFormula 5 5 c d) = incidence 5 5 c d := by decide +kernel
private theorem t_5_6 : ∀ c d : Fin 13, (leftFormula 5 6 c d || rightFormula 5 6 c d) = incidence 5 6 c d := by decide +kernel
private theorem t_5_7 : ∀ c d : Fin 13, (leftFormula 5 7 c d || rightFormula 5 7 c d) = incidence 5 7 c d := by decide +kernel
private theorem t_5_8 : ∀ c d : Fin 13, (leftFormula 5 8 c d || rightFormula 5 8 c d) = incidence 5 8 c d := by decide +kernel
private theorem t_5_9 : ∀ c d : Fin 13, (leftFormula 5 9 c d || rightFormula 5 9 c d) = incidence 5 9 c d := by decide +kernel
private theorem t_5_10 : ∀ c d : Fin 13, (leftFormula 5 10 c d || rightFormula 5 10 c d) = incidence 5 10 c d := by decide +kernel
private theorem t_5_11 : ∀ c d : Fin 13, (leftFormula 5 11 c d || rightFormula 5 11 c d) = incidence 5 11 c d := by decide +kernel
private theorem t_5_12 : ∀ c d : Fin 13, (leftFormula 5 12 c d || rightFormula 5 12 c d) = incidence 5 12 c d := by decide +kernel
private theorem t_5 : ∀ b c d : Fin 13, (leftFormula 5 b c d || rightFormula 5 b c d) = incidence 5 b c d := by
  intro b
  fin_cases b
  · exact t_5_0
  · exact t_5_1
  · exact t_5_2
  · exact t_5_3
  · exact t_5_4
  · exact t_5_5
  · exact t_5_6
  · exact t_5_7
  · exact t_5_8
  · exact t_5_9
  · exact t_5_10
  · exact t_5_11
  · exact t_5_12
private theorem t_6_0 : ∀ c d : Fin 13, (leftFormula 6 0 c d || rightFormula 6 0 c d) = incidence 6 0 c d := by decide +kernel
private theorem t_6_1 : ∀ c d : Fin 13, (leftFormula 6 1 c d || rightFormula 6 1 c d) = incidence 6 1 c d := by decide +kernel
private theorem t_6_2 : ∀ c d : Fin 13, (leftFormula 6 2 c d || rightFormula 6 2 c d) = incidence 6 2 c d := by decide +kernel
private theorem t_6_3 : ∀ c d : Fin 13, (leftFormula 6 3 c d || rightFormula 6 3 c d) = incidence 6 3 c d := by decide +kernel
private theorem t_6_4 : ∀ c d : Fin 13, (leftFormula 6 4 c d || rightFormula 6 4 c d) = incidence 6 4 c d := by decide +kernel
private theorem t_6_5 : ∀ c d : Fin 13, (leftFormula 6 5 c d || rightFormula 6 5 c d) = incidence 6 5 c d := by decide +kernel
private theorem t_6_6 : ∀ c d : Fin 13, (leftFormula 6 6 c d || rightFormula 6 6 c d) = incidence 6 6 c d := by decide +kernel
private theorem t_6_7 : ∀ c d : Fin 13, (leftFormula 6 7 c d || rightFormula 6 7 c d) = incidence 6 7 c d := by decide +kernel
private theorem t_6_8 : ∀ c d : Fin 13, (leftFormula 6 8 c d || rightFormula 6 8 c d) = incidence 6 8 c d := by decide +kernel
private theorem t_6_9 : ∀ c d : Fin 13, (leftFormula 6 9 c d || rightFormula 6 9 c d) = incidence 6 9 c d := by decide +kernel
private theorem t_6_10 : ∀ c d : Fin 13, (leftFormula 6 10 c d || rightFormula 6 10 c d) = incidence 6 10 c d := by decide +kernel
private theorem t_6_11 : ∀ c d : Fin 13, (leftFormula 6 11 c d || rightFormula 6 11 c d) = incidence 6 11 c d := by decide +kernel
private theorem t_6_12 : ∀ c d : Fin 13, (leftFormula 6 12 c d || rightFormula 6 12 c d) = incidence 6 12 c d := by decide +kernel
private theorem t_6 : ∀ b c d : Fin 13, (leftFormula 6 b c d || rightFormula 6 b c d) = incidence 6 b c d := by
  intro b
  fin_cases b
  · exact t_6_0
  · exact t_6_1
  · exact t_6_2
  · exact t_6_3
  · exact t_6_4
  · exact t_6_5
  · exact t_6_6
  · exact t_6_7
  · exact t_6_8
  · exact t_6_9
  · exact t_6_10
  · exact t_6_11
  · exact t_6_12
private theorem t_7_0 : ∀ c d : Fin 13, (leftFormula 7 0 c d || rightFormula 7 0 c d) = incidence 7 0 c d := by decide +kernel
private theorem t_7_1 : ∀ c d : Fin 13, (leftFormula 7 1 c d || rightFormula 7 1 c d) = incidence 7 1 c d := by decide +kernel
private theorem t_7_2 : ∀ c d : Fin 13, (leftFormula 7 2 c d || rightFormula 7 2 c d) = incidence 7 2 c d := by decide +kernel
private theorem t_7_3 : ∀ c d : Fin 13, (leftFormula 7 3 c d || rightFormula 7 3 c d) = incidence 7 3 c d := by decide +kernel
private theorem t_7_4 : ∀ c d : Fin 13, (leftFormula 7 4 c d || rightFormula 7 4 c d) = incidence 7 4 c d := by decide +kernel
private theorem t_7_5 : ∀ c d : Fin 13, (leftFormula 7 5 c d || rightFormula 7 5 c d) = incidence 7 5 c d := by decide +kernel
private theorem t_7_6 : ∀ c d : Fin 13, (leftFormula 7 6 c d || rightFormula 7 6 c d) = incidence 7 6 c d := by decide +kernel
private theorem t_7_7 : ∀ c d : Fin 13, (leftFormula 7 7 c d || rightFormula 7 7 c d) = incidence 7 7 c d := by decide +kernel
private theorem t_7_8 : ∀ c d : Fin 13, (leftFormula 7 8 c d || rightFormula 7 8 c d) = incidence 7 8 c d := by decide +kernel
private theorem t_7_9 : ∀ c d : Fin 13, (leftFormula 7 9 c d || rightFormula 7 9 c d) = incidence 7 9 c d := by decide +kernel
private theorem t_7_10 : ∀ c d : Fin 13, (leftFormula 7 10 c d || rightFormula 7 10 c d) = incidence 7 10 c d := by decide +kernel
private theorem t_7_11 : ∀ c d : Fin 13, (leftFormula 7 11 c d || rightFormula 7 11 c d) = incidence 7 11 c d := by decide +kernel
private theorem t_7_12 : ∀ c d : Fin 13, (leftFormula 7 12 c d || rightFormula 7 12 c d) = incidence 7 12 c d := by decide +kernel
private theorem t_7 : ∀ b c d : Fin 13, (leftFormula 7 b c d || rightFormula 7 b c d) = incidence 7 b c d := by
  intro b
  fin_cases b
  · exact t_7_0
  · exact t_7_1
  · exact t_7_2
  · exact t_7_3
  · exact t_7_4
  · exact t_7_5
  · exact t_7_6
  · exact t_7_7
  · exact t_7_8
  · exact t_7_9
  · exact t_7_10
  · exact t_7_11
  · exact t_7_12
private theorem t_8_0 : ∀ c d : Fin 13, (leftFormula 8 0 c d || rightFormula 8 0 c d) = incidence 8 0 c d := by decide +kernel
private theorem t_8_1 : ∀ c d : Fin 13, (leftFormula 8 1 c d || rightFormula 8 1 c d) = incidence 8 1 c d := by decide +kernel
private theorem t_8_2 : ∀ c d : Fin 13, (leftFormula 8 2 c d || rightFormula 8 2 c d) = incidence 8 2 c d := by decide +kernel
private theorem t_8_3 : ∀ c d : Fin 13, (leftFormula 8 3 c d || rightFormula 8 3 c d) = incidence 8 3 c d := by decide +kernel
private theorem t_8_4 : ∀ c d : Fin 13, (leftFormula 8 4 c d || rightFormula 8 4 c d) = incidence 8 4 c d := by decide +kernel
private theorem t_8_5 : ∀ c d : Fin 13, (leftFormula 8 5 c d || rightFormula 8 5 c d) = incidence 8 5 c d := by decide +kernel
private theorem t_8_6 : ∀ c d : Fin 13, (leftFormula 8 6 c d || rightFormula 8 6 c d) = incidence 8 6 c d := by decide +kernel
private theorem t_8_7 : ∀ c d : Fin 13, (leftFormula 8 7 c d || rightFormula 8 7 c d) = incidence 8 7 c d := by decide +kernel
private theorem t_8_8 : ∀ c d : Fin 13, (leftFormula 8 8 c d || rightFormula 8 8 c d) = incidence 8 8 c d := by decide +kernel
private theorem t_8_9 : ∀ c d : Fin 13, (leftFormula 8 9 c d || rightFormula 8 9 c d) = incidence 8 9 c d := by decide +kernel
private theorem t_8_10 : ∀ c d : Fin 13, (leftFormula 8 10 c d || rightFormula 8 10 c d) = incidence 8 10 c d := by decide +kernel
private theorem t_8_11 : ∀ c d : Fin 13, (leftFormula 8 11 c d || rightFormula 8 11 c d) = incidence 8 11 c d := by decide +kernel
private theorem t_8_12 : ∀ c d : Fin 13, (leftFormula 8 12 c d || rightFormula 8 12 c d) = incidence 8 12 c d := by decide +kernel
private theorem t_8 : ∀ b c d : Fin 13, (leftFormula 8 b c d || rightFormula 8 b c d) = incidence 8 b c d := by
  intro b
  fin_cases b
  · exact t_8_0
  · exact t_8_1
  · exact t_8_2
  · exact t_8_3
  · exact t_8_4
  · exact t_8_5
  · exact t_8_6
  · exact t_8_7
  · exact t_8_8
  · exact t_8_9
  · exact t_8_10
  · exact t_8_11
  · exact t_8_12
private theorem t_9_0 : ∀ c d : Fin 13, (leftFormula 9 0 c d || rightFormula 9 0 c d) = incidence 9 0 c d := by decide +kernel
private theorem t_9_1 : ∀ c d : Fin 13, (leftFormula 9 1 c d || rightFormula 9 1 c d) = incidence 9 1 c d := by decide +kernel
private theorem t_9_2 : ∀ c d : Fin 13, (leftFormula 9 2 c d || rightFormula 9 2 c d) = incidence 9 2 c d := by decide +kernel
private theorem t_9_3 : ∀ c d : Fin 13, (leftFormula 9 3 c d || rightFormula 9 3 c d) = incidence 9 3 c d := by decide +kernel
private theorem t_9_4 : ∀ c d : Fin 13, (leftFormula 9 4 c d || rightFormula 9 4 c d) = incidence 9 4 c d := by decide +kernel
private theorem t_9_5 : ∀ c d : Fin 13, (leftFormula 9 5 c d || rightFormula 9 5 c d) = incidence 9 5 c d := by decide +kernel
private theorem t_9_6 : ∀ c d : Fin 13, (leftFormula 9 6 c d || rightFormula 9 6 c d) = incidence 9 6 c d := by decide +kernel
private theorem t_9_7 : ∀ c d : Fin 13, (leftFormula 9 7 c d || rightFormula 9 7 c d) = incidence 9 7 c d := by decide +kernel
private theorem t_9_8 : ∀ c d : Fin 13, (leftFormula 9 8 c d || rightFormula 9 8 c d) = incidence 9 8 c d := by decide +kernel
private theorem t_9_9 : ∀ c d : Fin 13, (leftFormula 9 9 c d || rightFormula 9 9 c d) = incidence 9 9 c d := by decide +kernel
private theorem t_9_10 : ∀ c d : Fin 13, (leftFormula 9 10 c d || rightFormula 9 10 c d) = incidence 9 10 c d := by decide +kernel
private theorem t_9_11 : ∀ c d : Fin 13, (leftFormula 9 11 c d || rightFormula 9 11 c d) = incidence 9 11 c d := by decide +kernel
private theorem t_9_12 : ∀ c d : Fin 13, (leftFormula 9 12 c d || rightFormula 9 12 c d) = incidence 9 12 c d := by decide +kernel
private theorem t_9 : ∀ b c d : Fin 13, (leftFormula 9 b c d || rightFormula 9 b c d) = incidence 9 b c d := by
  intro b
  fin_cases b
  · exact t_9_0
  · exact t_9_1
  · exact t_9_2
  · exact t_9_3
  · exact t_9_4
  · exact t_9_5
  · exact t_9_6
  · exact t_9_7
  · exact t_9_8
  · exact t_9_9
  · exact t_9_10
  · exact t_9_11
  · exact t_9_12
private theorem t_10_0 : ∀ c d : Fin 13, (leftFormula 10 0 c d || rightFormula 10 0 c d) = incidence 10 0 c d := by decide +kernel
private theorem t_10_1 : ∀ c d : Fin 13, (leftFormula 10 1 c d || rightFormula 10 1 c d) = incidence 10 1 c d := by decide +kernel
private theorem t_10_2 : ∀ c d : Fin 13, (leftFormula 10 2 c d || rightFormula 10 2 c d) = incidence 10 2 c d := by decide +kernel
private theorem t_10_3 : ∀ c d : Fin 13, (leftFormula 10 3 c d || rightFormula 10 3 c d) = incidence 10 3 c d := by decide +kernel
private theorem t_10_4 : ∀ c d : Fin 13, (leftFormula 10 4 c d || rightFormula 10 4 c d) = incidence 10 4 c d := by decide +kernel
private theorem t_10_5 : ∀ c d : Fin 13, (leftFormula 10 5 c d || rightFormula 10 5 c d) = incidence 10 5 c d := by decide +kernel
private theorem t_10_6 : ∀ c d : Fin 13, (leftFormula 10 6 c d || rightFormula 10 6 c d) = incidence 10 6 c d := by decide +kernel
private theorem t_10_7 : ∀ c d : Fin 13, (leftFormula 10 7 c d || rightFormula 10 7 c d) = incidence 10 7 c d := by decide +kernel
private theorem t_10_8 : ∀ c d : Fin 13, (leftFormula 10 8 c d || rightFormula 10 8 c d) = incidence 10 8 c d := by decide +kernel
private theorem t_10_9 : ∀ c d : Fin 13, (leftFormula 10 9 c d || rightFormula 10 9 c d) = incidence 10 9 c d := by decide +kernel
private theorem t_10_10 : ∀ c d : Fin 13, (leftFormula 10 10 c d || rightFormula 10 10 c d) = incidence 10 10 c d := by decide +kernel
private theorem t_10_11 : ∀ c d : Fin 13, (leftFormula 10 11 c d || rightFormula 10 11 c d) = incidence 10 11 c d := by decide +kernel
private theorem t_10_12 : ∀ c d : Fin 13, (leftFormula 10 12 c d || rightFormula 10 12 c d) = incidence 10 12 c d := by decide +kernel
private theorem t_10 : ∀ b c d : Fin 13, (leftFormula 10 b c d || rightFormula 10 b c d) = incidence 10 b c d := by
  intro b
  fin_cases b
  · exact t_10_0
  · exact t_10_1
  · exact t_10_2
  · exact t_10_3
  · exact t_10_4
  · exact t_10_5
  · exact t_10_6
  · exact t_10_7
  · exact t_10_8
  · exact t_10_9
  · exact t_10_10
  · exact t_10_11
  · exact t_10_12
private theorem t_11_0 : ∀ c d : Fin 13, (leftFormula 11 0 c d || rightFormula 11 0 c d) = incidence 11 0 c d := by decide +kernel
private theorem t_11_1 : ∀ c d : Fin 13, (leftFormula 11 1 c d || rightFormula 11 1 c d) = incidence 11 1 c d := by decide +kernel
private theorem t_11_2 : ∀ c d : Fin 13, (leftFormula 11 2 c d || rightFormula 11 2 c d) = incidence 11 2 c d := by decide +kernel
private theorem t_11_3 : ∀ c d : Fin 13, (leftFormula 11 3 c d || rightFormula 11 3 c d) = incidence 11 3 c d := by decide +kernel
private theorem t_11_4 : ∀ c d : Fin 13, (leftFormula 11 4 c d || rightFormula 11 4 c d) = incidence 11 4 c d := by decide +kernel
private theorem t_11_5 : ∀ c d : Fin 13, (leftFormula 11 5 c d || rightFormula 11 5 c d) = incidence 11 5 c d := by decide +kernel
private theorem t_11_6 : ∀ c d : Fin 13, (leftFormula 11 6 c d || rightFormula 11 6 c d) = incidence 11 6 c d := by decide +kernel
private theorem t_11_7 : ∀ c d : Fin 13, (leftFormula 11 7 c d || rightFormula 11 7 c d) = incidence 11 7 c d := by decide +kernel
private theorem t_11_8 : ∀ c d : Fin 13, (leftFormula 11 8 c d || rightFormula 11 8 c d) = incidence 11 8 c d := by decide +kernel
private theorem t_11_9 : ∀ c d : Fin 13, (leftFormula 11 9 c d || rightFormula 11 9 c d) = incidence 11 9 c d := by decide +kernel
private theorem t_11_10 : ∀ c d : Fin 13, (leftFormula 11 10 c d || rightFormula 11 10 c d) = incidence 11 10 c d := by decide +kernel
private theorem t_11_11 : ∀ c d : Fin 13, (leftFormula 11 11 c d || rightFormula 11 11 c d) = incidence 11 11 c d := by decide +kernel
private theorem t_11_12 : ∀ c d : Fin 13, (leftFormula 11 12 c d || rightFormula 11 12 c d) = incidence 11 12 c d := by decide +kernel
private theorem t_11 : ∀ b c d : Fin 13, (leftFormula 11 b c d || rightFormula 11 b c d) = incidence 11 b c d := by
  intro b
  fin_cases b
  · exact t_11_0
  · exact t_11_1
  · exact t_11_2
  · exact t_11_3
  · exact t_11_4
  · exact t_11_5
  · exact t_11_6
  · exact t_11_7
  · exact t_11_8
  · exact t_11_9
  · exact t_11_10
  · exact t_11_11
  · exact t_11_12
private theorem t_12_0 : ∀ c d : Fin 13, (leftFormula 12 0 c d || rightFormula 12 0 c d) = incidence 12 0 c d := by decide +kernel
private theorem t_12_1 : ∀ c d : Fin 13, (leftFormula 12 1 c d || rightFormula 12 1 c d) = incidence 12 1 c d := by decide +kernel
private theorem t_12_2 : ∀ c d : Fin 13, (leftFormula 12 2 c d || rightFormula 12 2 c d) = incidence 12 2 c d := by decide +kernel
private theorem t_12_3 : ∀ c d : Fin 13, (leftFormula 12 3 c d || rightFormula 12 3 c d) = incidence 12 3 c d := by decide +kernel
private theorem t_12_4 : ∀ c d : Fin 13, (leftFormula 12 4 c d || rightFormula 12 4 c d) = incidence 12 4 c d := by decide +kernel
private theorem t_12_5 : ∀ c d : Fin 13, (leftFormula 12 5 c d || rightFormula 12 5 c d) = incidence 12 5 c d := by decide +kernel
private theorem t_12_6 : ∀ c d : Fin 13, (leftFormula 12 6 c d || rightFormula 12 6 c d) = incidence 12 6 c d := by decide +kernel
private theorem t_12_7 : ∀ c d : Fin 13, (leftFormula 12 7 c d || rightFormula 12 7 c d) = incidence 12 7 c d := by decide +kernel
private theorem t_12_8 : ∀ c d : Fin 13, (leftFormula 12 8 c d || rightFormula 12 8 c d) = incidence 12 8 c d := by decide +kernel
private theorem t_12_9 : ∀ c d : Fin 13, (leftFormula 12 9 c d || rightFormula 12 9 c d) = incidence 12 9 c d := by decide +kernel
private theorem t_12_10 : ∀ c d : Fin 13, (leftFormula 12 10 c d || rightFormula 12 10 c d) = incidence 12 10 c d := by decide +kernel
private theorem t_12_11 : ∀ c d : Fin 13, (leftFormula 12 11 c d || rightFormula 12 11 c d) = incidence 12 11 c d := by decide +kernel
private theorem t_12_12 : ∀ c d : Fin 13, (leftFormula 12 12 c d || rightFormula 12 12 c d) = incidence 12 12 c d := by decide +kernel
private theorem t_12 : ∀ b c d : Fin 13, (leftFormula 12 b c d || rightFormula 12 b c d) = incidence 12 b c d := by
  intro b
  fin_cases b
  · exact t_12_0
  · exact t_12_1
  · exact t_12_2
  · exact t_12_3
  · exact t_12_4
  · exact t_12_5
  · exact t_12_6
  · exact t_12_7
  · exact t_12_8
  · exact t_12_9
  · exact t_12_10
  · exact t_12_11
  · exact t_12_12
theorem table : ∀ a b c d : Fin 13, (leftFormula a b c d || rightFormula a b c d) = incidence a b c d := by
  intro a
  fin_cases a
  · exact t_0
  · exact t_1
  · exact t_2
  · exact t_3
  · exact t_4
  · exact t_5
  · exact t_6
  · exact t_7
  · exact t_8
  · exact t_9
  · exact t_10
  · exact t_11
  · exact t_12

theorem covers (a b c d : Fin 13) :
    (wire leftWire a b c d || wire rightWire a b c d) = incidence a b c d := by
  rw [leftSpec, rightSpec]
  exact table a b c d

theorem leftOnly : wire leftWire 0 0 0 0 = true ∧ wire rightWire 0 0 0 0 = false := by
  rw [leftSpec, rightSpec]
  decide

theorem rightOnly : wire rightWire 12 12 12 12 = true ∧ wire leftWire 12 12 12 12 = false := by
  rw [leftSpec, rightSpec]
  decide

end Plane7290Upper

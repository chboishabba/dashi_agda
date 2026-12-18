module DASHI.Moonshine.CM163BishopHecke41AllIntegerNodesAcceptanceExact where

-- PAPER 9 G1/G2 NATIVE ACCEPTANCE ONLY, unexecuted.
-- This is intentionally a separate entrypoint. It must fail closed
-- if ANY concrete matrix or target-node decision is not definitionally yes.
-- No fabricated numerical receipt, postulate, trustMe or analytic promotion.
open import Relation.Nullary.Decidable.Core using (from-yes)
import DASHI.Moonshine.CM163Hecke41FullIntegerMatrixExact as M
import DASHI.Moonshine.CM163BishopHecke41PrimaryIntegerNodesAcceptanceExact as Primary

module N = Primary.N

unit : N.R.L.W.UnitGate
unit = Primary.unit

newton : M.NewtonGate M.C.j (M.elementaries M.C.j)
newton = from-yes M.originalNewtonCheck

columns : M.ColumnGate M.C.j (M.elementaries M.C.j) M.originalMatrix
columns = from-yes M.originalColumnCheck

symmetry : M.SymmetryGate M.originalMatrix
symmetry = Primary.symmetry

packet : M.PacketGate M.originalMatrix
packet = from-yes M.originalPacketCheck

nodes : N.NodeGates
nodes = Primary.nodes

-- Only finite prefix and pole-removal identities may be consumed here.
-- Global residual zero and all-real FullIdentity still require
-- independent constructive analytic and interpolation theorems.

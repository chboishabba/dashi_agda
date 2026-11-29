module DASHI.Moonshine.CM163BishopHecke41PrimaryIntegerNodesAcceptanceExact where

-- Primary terminal's exact finite cut: original unit, symmetric candidate,
-- and ALL 43 original integer-specialization gates. SOURCE-WRITTEN / UNRUN.
-- Newton/column/packet strengthening is separately checked by
-- AllIntegerNodesAcceptanceExact. No decision is replaced by a receipt.
open import Relation.Nullary.Decidable.Core using (from-yes)
import DASHI.Moonshine.CM163Hecke41FullIntegerMatrixExact as M
import DASHI.Moonshine.CM163BishopHecke41AllIntegerNodesExact as Nodes
import DASHI.Foundations.BishopConcreteElementaryCutsetExact as Concrete
import DASHI.Moonshine.CM163BishopHecke41IntegerPrefixCertificateExact as Cert

module N = Nodes.At Concrete.concreteCutset

unit : N.R.L.W.UnitGate
unit = from-yes Cert.unitCheck

symmetry : M.SymmetryGate M.originalMatrix
symmetry = from-yes M.originalSymmetryCheck

nodes : N.NodeGates
nodes = from-yes N.nodes?

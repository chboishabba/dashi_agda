module DASHI.Governance.SOTAExternalityAdaptersExact where

------------------------------------------------------------------------
-- Compatibility entry point.
--
-- The generic string-only manifests formerly in this module are superseded
-- by the direct typed integration below. Existing callers should use the
-- imported owner objects and typed 93-receipt bindings.
------------------------------------------------------------------------

import DASHI.Governance.SOTAExternalityAdaptersIntegratedExact as Integrated

open Integrated public

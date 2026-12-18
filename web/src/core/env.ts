import type { Signature } from './signature';
import type { ModalSys } from './system';
import type { Registry } from './tree';
import type { VarRegistry } from './vars';

/** What checking needs besides the lines: the signature, the system, the node registry and the
 *  variable registry. */
export interface Env { sig: Signature; sys: ModalSys; reg: Registry; vars: VarRegistry }

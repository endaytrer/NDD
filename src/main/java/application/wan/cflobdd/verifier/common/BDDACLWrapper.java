/*
 * Atomic Predicates Verifier
 * 
 * Copyright (c) 2013 UNIVERSITY OF TEXAS AUSTIN. All rights reserved. Developed
 * by: HONGKUN YANG and SIMON S. LAM http://www.cs.utexas.edu/users/lam/NRL/
 * Copyright (c) 2022, 2025 ANTS Lab, Xi'an Jiaotong University
 * 
 * Permission is hereby granted, free of charge, to any person obtaining a copy
 * of this software and associated documentation files (the "Software"), to deal
 * with the Software without restriction, including without limitation the
 * rights to use, copy, modify, merge, publish, distribute, sublicense, and/or
 * sell copies of the Software, and to permit persons to whom the Software is
 * furnished to do so, subject to the following conditions:
 * 
 * 1. Redistributions of source code must retain the above copyright notice,
 * this list of conditions and the following disclaimers.
 * 
 * 2. Redistributions in binary form must reproduce the above copyright notice,
 * this list of conditions and the following disclaimers in the documentation
 * and/or other materials provided with the distribution.
 * 
 * 3. Neither the name of the UNIVERSITY OF TEXAS AUSTIN nor the names of the
 * developers may be used to endorse or promote products derived from this
 * Software without specific prior written permission.
 * 
 * 4. Any report or paper describing results derived from using any part of this
 * Software must cite the following publication of the developers: Hongkun Yang
 * and Simon S. Lam, Real-time Verification of Network Properties using Atomic
 * Predicates, IEEE/ACM Transactions on Networking, April 2016, Volume 24, No.
 * 2, pages 887-900 (first published March 2015, Digital Object Identifier:
 * 10.1109/TNET.2015.2398197).
 * 
 * 
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 * CONTRIBUTORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 * OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS WITH
 * THE SOFTWARE.
 */

package application.wan.cflobdd.verifier.common;

import java.io.IOException;
import java.io.Serializable;
import java.util.*;

import org.ants.cflobdd.CFLOBDD;

/**
 * Computes BDD for ACL rules and Forwardding rules
 * 
 * 
 * Note: The true, false, bdd variables, the negation of bdd variables: their
 * reference count are already set to maximal, so they will never be garbage
 * collected. And no need to worry about the reference count for them.
 *
 */
public class BDDACLWrapper implements Serializable {

	/**
	 * 
	 */
	private static final long serialVersionUID = 7284490986562707221L;
	/**
	 * the arrays store BDD variables.
	 */
	final static int protocolBits = 8;
	CFLOBDD[] protocol; // protocol[0] is the lowest bits
	final static int portBits = 16;
	CFLOBDD[] srcPort;
	CFLOBDD[] dstPort;
	final static int ipBits = 32;
	CFLOBDD[] srcIP;
	CFLOBDD[] dstIP;
	public final static int totalBits = protocolBits + portBits * 2 + ipBits * 2;
	public final static int level = 7;
	public final static CFLOBDD bddTrue = CFLOBDD.createTrue(level);
	public final static CFLOBDD bddFalse = CFLOBDD.createFalse(level);
	CFLOBDD DstIPField;
	CFLOBDD SrcIPField;
	CFLOBDD IPField;

	public int total_bits;

	/**
	 * for readability. In bdd: 0 is the false node 1 is the true node
	 */

	public BDDACLWrapper() {
		// aclBDD = new BDD(700000, 700000); //purdue
		// aclBDD = new BDD(400000, 400000); //stanford
		// aclBDD = new BDD(400000, 400000); //internet2
		// aclBDD = new BDD(350000, 350000);
		// aclBDD = new BDD(100000000, 10000000);
		// aclBDD = new BDD(10000000, 10000000); // campus
		// aclBDD = new BDD(Parameters.BDD_TABLE_SIZE, Parameters.BDD_TABLE_SIZE);

		protocol = new CFLOBDD[protocolBits];
		srcPort = new CFLOBDD[portBits];
		dstPort = new CFLOBDD[portBits];
		srcIP = new CFLOBDD[ipBits];
		dstIP = new CFLOBDD[ipBits];

		/**
		 * will try more orders of variables
		 */
		DeclareSrcIP();
		DeclareDstIP();
		DeclareSrcPort();
		DeclareDstPort();
		DeclareProtocol();

		DstIPField = AndInBatch(dstIP);
		SrcIPField = AndInBatch(srcIP);
		IPField = CFLOBDD.and(DstIPField, SrcIPField);

		total_bits = ipBits * 2 + portBits * 2 + protocolBits;
	}

	public HashMap<String, CFLOBDD> getfwdbdds(ArrayList<ForwardingRule> fws) {
		CFLOBDD alreadyfwded = bddFalse.clone();
		HashMap<String, CFLOBDD> fwdbdds = new HashMap<String, CFLOBDD>();
		int longestmatch = 32;

		// int prefixchk = encodeDstIPPrefix(2148270417L, 32);

		for (int i = longestmatch; i >= 0; i--) {
			for (int j = 0; j < fws.size(); j++) {
				ForwardingRule onefw = fws.get(j);
				if (onefw.getprefixlen() == i) {

					String iname = onefw.getiname();
					// int[] ipbin = Utility.CalBinRep(onefw.getdestip(),
					// ipBits);
					// int[] ipbinprefix = new int[onefw.getprefixlen()];
					// for(int k = 0; k < onefw.getprefixlen(); k ++)
					// {
					// ipbinprefix[k] = ipbin[k + ipBits -
					// onefw.getprefixlen()];
					// }
					// int entrybdd = EncodePrefix(ipbinprefix, dstIP, ipBits);
					CFLOBDD entrybdd = encodeDstIPPrefix(onefw.getdestip(), onefw.getprefixlen());
					CFLOBDD notalreadyfwded = CFLOBDD.not(alreadyfwded);
					CFLOBDD toadd = CFLOBDD.and(entrybdd, notalreadyfwded);
					notalreadyfwded.deref();
					CFLOBDD altmp = CFLOBDD.or(alreadyfwded, entrybdd);
					alreadyfwded.deref();
					alreadyfwded = altmp;
					onefw.setBDDRep(entrybdd);
					// aclBDD.deref(entrybdd);

					/*
					 * if(aclBDD.and(prefixchk, toadd) > 0) { System.out.println(onefw); }
					 */

					if (fwdbdds.containsKey(iname)) {
						CFLOBDD oldkey = fwdbdds.get(iname);
						CFLOBDD newkey = CFLOBDD.or(toadd, oldkey);
						toadd.deref();
						oldkey.deref();
						fwdbdds.put(iname, newkey);
					} else {
						fwdbdds.put(iname, toadd);
					}
				}
			}
		}
		alreadyfwded.deref();
		return fwdbdds;
	}

	public HashMap<String, CFLOBDD> getfwdbdds_no_store(ArrayList<ForwardingRule> fws) {
		CFLOBDD alreadyfwded = bddFalse.clone();
		HashMap<String, CFLOBDD> fwdbdds = new HashMap<String, CFLOBDD>();
		int longestmatch = 32;

		// int prefixchk = encodeDstIPPrefix(2148270417L, 32);

		for (int i = longestmatch; i >= 0; i--) {
			for (int j = 0; j < fws.size(); j++) {
				ForwardingRule onefw = fws.get(j);
				if (onefw.getprefixlen() == i) {

					String iname = onefw.getiname();
					// int[] ipbin = Utility.CalBinRep(onefw.getdestip(),
					// ipBits);
					// int[] ipbinprefix = new int[onefw.getprefixlen()];
					// for(int k = 0; k < onefw.getprefixlen(); k ++)
					// {
					// ipbinprefix[k] = ipbin[k + ipBits -
					// onefw.getprefixlen()];
					// }
					// int entrybdd = EncodePrefix(ipbinprefix, dstIP, ipBits);
					CFLOBDD entrybdd = encodeDstIPPrefix(onefw.getdestip(), onefw.getprefixlen());

					CFLOBDD notalreadyfwded = CFLOBDD.not(alreadyfwded);
					CFLOBDD toadd = CFLOBDD.and(entrybdd, notalreadyfwded);
					notalreadyfwded.deref();
					CFLOBDD altmp = CFLOBDD.or(alreadyfwded, entrybdd);
					alreadyfwded.deref();
					alreadyfwded = altmp;
					// onefw.setBDDRep(entrybdd);
					entrybdd.deref();

					/*
					 * if(aclBDD.and(prefixchk, toadd) > 0) { System.out.println(onefw); }
					 */

					if (fwdbdds.containsKey(iname)) {
						CFLOBDD oldkey = fwdbdds.get(iname);
						CFLOBDD newkey = CFLOBDD.or(toadd, oldkey);
						toadd.deref();
						oldkey.deref();
						fwdbdds.put(iname, newkey);
					} else {
						fwdbdds.put(iname, toadd);
					}
				}
			}
		}
		alreadyfwded.deref();
		return fwdbdds;
	}

	/**
	 * from shorted to longest
	 * 
	 * @param fws
	 * @return
	 */
	public HashMap<String, CFLOBDD> getfwdbdds_sorted_no_store(ArrayList<ForwardingRule> fws) {
		CFLOBDD alreadyfwded = bddFalse.clone();
		HashMap<String, CFLOBDD> fwdbdds = new HashMap<String, CFLOBDD>();

		// int prefixchk = encodeDstIPPrefix(2148270417L, 32);

		for (int j = fws.size() - 1; j >= 0; j--) {
			ForwardingRule onefw = fws.get(j);
			// System.out.println(j);

			String iname = onefw.getiname();
			// int[] ipbin = Utility.CalBinRep(onefw.getdestip(), ipBits);
			// int[] ipbinprefix = new int[onefw.getprefixlen()];
			// for(int k = 0; k < onefw.getprefixlen(); k ++)
			// {
			// ipbinprefix[k] = ipbin[k + ipBits - onefw.getprefixlen()];
			// }
			// int entrybdd = EncodePrefix(ipbinprefix, dstIP, ipBits);
			CFLOBDD entrybdd = encodeDstIPPrefix(onefw.getdestip(), onefw.getprefixlen());

			CFLOBDD notalreadyfwded = CFLOBDD.not(alreadyfwded);
			CFLOBDD toadd = CFLOBDD.and(entrybdd, notalreadyfwded);
			notalreadyfwded.deref();
			CFLOBDD altmp = CFLOBDD.or(alreadyfwded, entrybdd);
			alreadyfwded.deref();
			alreadyfwded = altmp;
			// onefw.setBDDRep(entrybdd);
			entrybdd.deref();

			/*
			 * if(aclBDD.and(prefixchk, toadd) > 0) { System.out.println(onefw); }
			 */

			if (fwdbdds.containsKey(iname)) {
				CFLOBDD oldkey = fwdbdds.get(iname);
				CFLOBDD newkey = CFLOBDD.or(toadd, oldkey);
				toadd.deref();
				oldkey.deref();
				fwdbdds.put(iname, newkey);
			} else {
				fwdbdds.put(iname, toadd);
			}

		}

		alreadyfwded.deref();
		return fwdbdds;
	}

	/**
	 * bdd for each rule is computed
	 * 
	 * @param fws
	 * @return
	 */
	public HashMap<String, CFLOBDD> getfwdbdds2(ArrayList<ForwardingRule> fws) {
		CFLOBDD alreadyfwded = bddFalse.clone();

		HashMap<String, CFLOBDD> fwdbdds = new HashMap<String, CFLOBDD>();
		int longestmatch = 32;
		for (int i = longestmatch; i >= 0; i--) {
			for (int j = 0; j < fws.size(); j++) {
				ForwardingRule onefw = fws.get(j);
				if (onefw.getprefixlen() == i) {
					String iname = onefw.getiname();
					// int[] ipbin = Utility.CalBinRep(onefw.getdestip(),
					// ipBits);
					// int[] ipbinprefix = new int[onefw.getprefixlen()];
					// for(int k = 0; k < onefw.getprefixlen(); k ++)
					// {
					// ipbinprefix[k] = ipbin[k + ipBits -
					// onefw.getprefixlen()];
					// }
					// int entrybdd = EncodePrefix(ipbinprefix, dstIP, ipBits);
					CFLOBDD entrybdd = onefw.getBDDRep();
					CFLOBDD notalreadyfwded = CFLOBDD.not(alreadyfwded);
					CFLOBDD toadd = CFLOBDD.and(entrybdd, notalreadyfwded);
					notalreadyfwded.deref();
					CFLOBDD altmp = CFLOBDD.or(alreadyfwded, entrybdd);
					alreadyfwded.deref();
					alreadyfwded = altmp;

					if (fwdbdds.containsKey(iname)) {
						CFLOBDD oldkey = fwdbdds.get(iname);
						CFLOBDD newkey = CFLOBDD.or(toadd, oldkey);
						toadd.deref();
						oldkey.deref();
						fwdbdds.put(iname, newkey);
					} else {
						fwdbdds.put(iname, toadd);
					}
				}
			}
		}
		alreadyfwded.deref();
		return fwdbdds;
	}

	public CFLOBDD encodeSrcIPPrefix(long ipaddr, int prefixlen) {
		int[] ipbin = Utility.CalBinRep(ipaddr, ipBits);
		int[] ipbinprefix = new int[prefixlen];
		for (int k = 0; k < prefixlen; k++) {
			ipbinprefix[k] = ipbin[k + ipBits - prefixlen];
		}
		CFLOBDD entrybdd = EncodePrefix(ipbinprefix, srcIP, ipBits);
		return entrybdd;
	}

	public CFLOBDD encodeDstIPPrefix(long ipaddr, int prefixlen) {
		int[] ipbin = Utility.CalBinRep(ipaddr, ipBits);
		int[] ipbinprefix = new int[prefixlen];
		for (int k = 0; k < prefixlen; k++) {
			ipbinprefix[k] = ipbin[k + ipBits - prefixlen];
		}
		CFLOBDD entrybdd = EncodePrefix(ipbinprefix, dstIP, ipBits);
		return entrybdd;
	}

	/**
	 * 
	 * @param fwdbdds
	 * @return the set of fwdbdds which might be changed
	 */
	public HashSet<String> getDependencySet(ForwardingRule fwdr, HashMap<String, CFLOBDD> fwdbdds) {
		HashSet<String> ports = new HashSet<String>();
		CFLOBDD entrybdd = fwdr.getBDDRep();
		if (fwdbdds.keySet().contains(fwdr.getiname())) {
			CFLOBDD onebdd = fwdbdds.get(fwdr.getiname()); // is a reference
			if (entrybdd.equals(CFLOBDD.and(entrybdd, onebdd))) {
				return ports;
			} else {
				ports.add(fwdr.getiname());
				for (String port : fwdbdds.keySet()) {
					if (!port.equals(fwdr.getiname())) {
						onebdd = fwdbdds.get(port);
						if (!CFLOBDD.and(entrybdd, onebdd).equals(bddFalse)) {
							ports.add(port);
						}
					}
				}
			}
		} else {
			ports.add(fwdr.getiname());
			for (String port : fwdbdds.keySet()) {
				CFLOBDD onebdd = fwdbdds.get(port);
				if (!CFLOBDD.and(entrybdd, onebdd).equals(bddFalse)) {
					ports.add(port);
				}
			}
		}

		return ports;
	}

	public CFLOBDD getlongP(ForwardingRule onefw, ArrayList<ForwardingRule> fws) {
		CFLOBDD longP = bddFalse.clone();

		for (ForwardingRule of : fws) {
			if (onefw.getprefixlen() <= of.getprefixlen()) {
				CFLOBDD tmp = CFLOBDD.or(longP, of.getBDDRep());
				longP.deref();
				longP = tmp;
			}
		}

		return longP;
	}

	/**
	 * 
	 * @param subs     - has ip information
	 * @param rawBDD
	 * @param reftimes - the res need to be referenced for several times
	 * @return
	 */
	public CFLOBDD encodeACLin(ArrayList<Subnet> subs, CFLOBDD rawBDD, int reftimes) {
		// dest ip
		if (subs == null) {
			// multipleref(rawBDD, reftimes);
			return rawBDD;
		}
		CFLOBDD destipbdd = encodeDstIPPrefixs(subs);
		CFLOBDD notdestip = CFLOBDD.not(destipbdd);
		CFLOBDD res = CFLOBDD.or(notdestip, rawBDD);

		// multipleref(res, reftimes);
		destipbdd.deref();
		notdestip.deref();
		return res;
	}

	public CFLOBDD encodeACLout(ArrayList<Subnet> subs, CFLOBDD rawBDD, int reftimes) {
		if (subs == null) {
			// multipleref(rawBDD, reftimes);
			return rawBDD;
		}
		// src ip
		CFLOBDD srcipbdd = encodeSrcIPPrefixs(subs);
		CFLOBDD notsrctip = CFLOBDD.not(srcipbdd);
		CFLOBDD res = CFLOBDD.or(notsrctip, rawBDD);

		// multipleref(res, reftimes);
		srcipbdd.deref();
		notsrctip.deref();
		return res;
	}

	public CFLOBDD encodeDstIPPrefixs(ArrayList<Subnet> subs) {
		CFLOBDD res = bddFalse.clone();
		for (int i = 0; i < subs.size(); i++) {
			Subnet onesub = subs.get(i);
			CFLOBDD dstipbdd = encodeDstIPPrefix(onesub.getipaddr(), onesub.getprefixlen());
			CFLOBDD tmp = CFLOBDD.or(res, dstipbdd);
			res.deref();
			dstipbdd.deref();
			res = tmp;
		}
		return res;
	}

	public CFLOBDD encodeSrcIPPrefixs(ArrayList<Subnet> subs) {
		CFLOBDD res = bddFalse.clone();
		for (int i = 0; i < subs.size(); i++) {
			Subnet onesub = subs.get(i);
			CFLOBDD srcipbdd = encodeSrcIPPrefix(onesub.getipaddr(), onesub.getprefixlen());
			CFLOBDD tmp = CFLOBDD.or(res, srcipbdd);
			res.deref();
			srcipbdd.deref();
			res = tmp;
		}
		return res;
	}

	/**
	 * 
	 * @return the size of bdd (in bytes)
	 */
	public long BDDSize() {
		//TODO: unimplemented
		System.err.println("BDDSize is not implemented");
		return 0;
	}

	private void DeclareVars(CFLOBDD[] vars, int bits) {
		for (int i = bits - 1; i >= 0; i--) {
			vars[i] = CFLOBDD.createVar(i, level);
		}
	}

	// protocol is 8 bits
	private void DeclareProtocol() {
		DeclareVars(protocol, protocolBits);
	}

	private void DeclareSrcPort() {
		DeclareVars(srcPort, portBits);
	}

	private void DeclareDstPort() {
		DeclareVars(dstPort, portBits);
	}

	private void DeclareSrcIP() {
		DeclareVars(srcIP, ipBits);
	}

	private void DeclareDstIP() {
		DeclareVars(dstIP, ipBits);
	}

	/**
	 * @param vars - a list of bdd nodes that we do not need anymore
	 */
	public void DerefInBatch(CFLOBDD[] vars) {
		for (int i = 0; i < vars.length; i++) {
			vars[i].deref();
		}
	}

	/**
	 * 
	 * @param acls - the acl that needs to be transformed to bdd
	 * @return a bdd node that represents the acl
	 */
	public CFLOBDD ConvertACLs(LinkedList<ACLRule> acls) throws Throwable {
		if (acls.size() == 0) {
			// no need to ref the false node
			return bddFalse;
		}
		CFLOBDD res = bddFalse.clone();
		CFLOBDD denyBuffer = bddFalse.clone();
		CFLOBDD denyBufferNot = bddTrue.clone();
		for (int i = 0; i < acls.size(); i++) {
			ACLRule acl = acls.get(i);
			// g has been referenced
			CFLOBDD g = ConvertACLRule(acl);

			if (ACLRule.CheckPermit(acl)) {
				if (res.equals(bddFalse)) {
					if (denyBuffer.equals(bddFalse)) {
						res = g;
					} else {
						CFLOBDD tempnode = CFLOBDD.and(g, denyBufferNot);
						res = tempnode;
						g.deref();
					}
				} else {
					if (denyBuffer.equals(bddFalse)) {
						// just combine the current res and g
						CFLOBDD tempnode = CFLOBDD.or(res, g);
						DerefInBatch(new CFLOBDD[] { res, g });
						res = tempnode;
					} else {
						// the general case
						CFLOBDD tempnode = CFLOBDD.and(g, denyBufferNot);
						g.deref();

						CFLOBDD tempnode2 = CFLOBDD.or(res, tempnode);
						DerefInBatch(new CFLOBDD[] { res, tempnode });
						res = tempnode2;
					}
				}

			} else {
				/**
				 * combine to the denyBuffer
				 */
				if (denyBuffer.equals(bddFalse)) {
					denyBuffer = g;
					denyBufferNot = CFLOBDD.not(g);
				} else {
					CFLOBDD tempnode = CFLOBDD.or(denyBuffer, g);
					DerefInBatch(new CFLOBDD[] { denyBuffer, g });
					denyBuffer = tempnode;

					denyBufferNot.deref();
					denyBufferNot = CFLOBDD.not(denyBuffer);
				}
			}
			// System.out.println(acl);
			// System.out.println(res);
		}
		/**
		 * we need to de-ref denyBuffer, denyBufferNot
		 */
		// DerefInBatch(new int[]{denyBuffer, denyBufferNot});
		denyBufferNot.deref();
		denyBuffer.deref();
		return res;
	}

	/**
	 * 
	 * @param aclr - an acl rule
	 * @return a bdd node representing this rule
	 */
	public CFLOBDD ConvertACLRule(ACLRule aclr) {
		/**
		 * protocol
		 */
		// no need to ref the true node
		CFLOBDD protocolNode = bddTrue.clone();
		if (aclr.protocolLower == null || aclr.protocolLower.equalsIgnoreCase("any")) {
			// do nothing, just a shortcut
		} else {
			Range r = ACLRule.convertProtocolToRange(aclr.protocolLower, aclr.protocolUpper);
			protocolNode = ConvertProtocol(r);
		}

		/**
		 * src port
		 */
		CFLOBDD srcPortNode = bddTrue.clone();
		if (aclr.sourcePortLower == null || aclr.sourcePortLower.equalsIgnoreCase("any")) {
			// do nothing, just a shortcut
		} else {
			Range r = ACLRule.convertPortToRange(aclr.sourcePortLower, aclr.sourcePortUpper);
			srcPortNode = ConvertSrcPort(r);
		}

		/**
		 * dst port
		 */
		CFLOBDD dstPortNode = bddTrue.clone();
		if (aclr.destinationPortLower == null || aclr.destinationPortLower.equalsIgnoreCase("any")) {
			// do nothing, just a shortcut
		} else {
			Range r = ACLRule.convertPortToRange(aclr.destinationPortLower, aclr.destinationPortUpper);
			dstPortNode = ConvertDstPort(r);
		}

		/**
		 * src IP
		 */
		CFLOBDD srcIPNode = ConvertIPAddress(aclr.source, aclr.sourceWildcard, srcIP);



		/**
		 * dst IP
		 */
		CFLOBDD dstIPNode = ConvertIPAddress(aclr.destination, aclr.destinationWildcard, dstIP);

		// put them together
		CFLOBDD[] fiveFields = { protocolNode, srcPortNode, dstPortNode, srcIPNode, dstIPNode };
		CFLOBDD tempnode = AndInBatch(fiveFields);
		// clean up internal nodes
		DerefInBatch(fiveFields);

		return tempnode;
	}

	// bdd1 and (not bdd2)
	public CFLOBDD diff(CFLOBDD bdd1, CFLOBDD bdd2) {
		CFLOBDD not2 = CFLOBDD.not(bdd2);
		CFLOBDD diff = CFLOBDD.and(bdd1, not2);
		not2.deref();

		return diff;
	}

	// bdd1 <- bdd1 and (not bdd2)
	public CFLOBDD diffto(CFLOBDD bdd1, CFLOBDD bdd2) {
		CFLOBDD not2 = CFLOBDD.not(bdd2);
		CFLOBDD diff = CFLOBDD.and(bdd1, not2);
		not2.deref();
		bdd1.deref();
		// System.out.println(bdd1 + ": " + aclBDD.getRef(bdd1));

		return diff;
	}

	/**
	 * @param bddnodes - an array of bdd nodes
	 * @return - the bdd node which is the AND of all input nodes all temporary
	 *         nodes are de-referenced. the input nodes are not de-referenced.
	 */
	public CFLOBDD AndInBatch(CFLOBDD[] bddnodes) {
		CFLOBDD tempnode = bddTrue.clone();
		for (int i = 0; i < bddnodes.length; i++) {
			if (i == 0) {
				tempnode.deref();
				tempnode = bddnodes[i].clone();
			} else {
				if (bddnodes[i].equals(bddTrue)) {
					// short cut, TRUE does not affect anything
					continue;
				}
				if (bddnodes[i].equals(bddFalse)) {
					// short cut, once FALSE, the result is false
					// the current tempnode is useless now
					tempnode.deref();
					tempnode = bddFalse.clone();
					break;
				}
				CFLOBDD tempnode2 = CFLOBDD.and(tempnode, bddnodes[i]);
				// do not need current tempnode
				tempnode.deref();
				// refresh
				tempnode = tempnode2;
			}
		}
		return tempnode;
	}

	/**
	 * @param bddnodes - an array of bdd nodes
	 * @return - the bdd node which is the AND of all input nodes all temporary
	 *         nodes are de-referenced. the input nodes are not de-referenced.
	 */
	public CFLOBDD AndInBatch(HashSet<CFLOBDD> bddnodes) {
		int count = 0;
		CFLOBDD tempnode = bddFalse.clone();
		for (CFLOBDD bddnode : bddnodes) {
			if (count == 0) {
				tempnode.deref();
				tempnode = bddnode.clone();
			} else {
				if (bddnode.equals(bddFalse)) {
					// short cut, FALSE does not affect anything
					continue;
				}
				if (bddnode.equals(bddTrue)) {
					// short cut, once TRUE, the result is true
					// the current tempnode is useless now
					tempnode.deref();
					tempnode = bddTrue.clone();
					break;
				}
				CFLOBDD tempnode2 = CFLOBDD.and(tempnode, bddnode);
				// do not need current tempnode
				tempnode.deref();
				// refresh
				tempnode = tempnode2;
			}
			count++;
		}
		return tempnode;
	}

	/**
	 * @param bddnodes - an array of bdd nodes
	 * @return - the bdd node which is the OR of all input nodes all temporary nodes
	 *         are de-referenced. the input nodes are not de-referenced.
	 */
	public CFLOBDD OrInBatch(CFLOBDD[] bddnodes) {
		CFLOBDD tempnode = bddFalse.clone();
		for (int i = 0; i < bddnodes.length; i++) {
			if (i == 0) {
				tempnode = bddnodes[i].clone();
			} else {
				if (bddnodes[i].equals(bddFalse)) {
					// short cut, FALSE does not affect anything
					continue;
				}
				if (bddnodes[i].equals(bddTrue)) {
					// short cut, once TRUE, the result is true
					// the current tempnode is useless now
					tempnode.deref();
					tempnode = bddTrue.clone();
					break;
				}
				CFLOBDD tempnode2 = CFLOBDD.or(tempnode, bddnodes[i]);
				// do not need current tempnode
				tempnode.deref();
				// refresh
				tempnode = tempnode2;
			}
		}
		return tempnode;
	}

	public CFLOBDD OrInBatch(HashSet<CFLOBDD> bddnodes) {
		int count = 0;
		CFLOBDD tempnode = bddFalse.clone();
		for (CFLOBDD bddnode : bddnodes) {
			if (count == 0) {
				tempnode.deref();
				tempnode = bddnode.clone();
			} else {
				if (bddnode.equals(bddFalse)) {
					// short cut, FALSE does not affect anything
					continue;
				}
				if (bddnode.equals(bddTrue)) {
					// short cut, once TRUE, the result is true
					// the current tempnode is useless now
					tempnode.deref();
					tempnode = bddTrue.clone();
					break;
				}
				CFLOBDD tempnode2 = CFLOBDD.or(tempnode, bddnode);
				// do not need current tempnode
				tempnode.deref();
				// refresh
				tempnode = tempnode2;
			}
			count++;
		}
		return tempnode;
	}

	/**
	 * @param IP address and mask
	 * @return the corresponding bdd node
	 */
	protected CFLOBDD ConvertIPAddress(String IP, String Mask, CFLOBDD[] vars) {
		CFLOBDD tempnode = bddTrue.clone();
		// case 1 IP = any
		if (IP == null || IP.equalsIgnoreCase("any")) {
			// return TRUE node
			return tempnode;
		}

		// binary representation of IP address
		int[] ipbin = Utility.IPBinRep(IP);
		// case 2 Mask = null
		if (Mask == null) {
			// no mask is working
			return EncodePrefix(ipbin, vars, ipBits);
		} else {
			int[] maskbin = Utility.IPBinRep(Mask);
			int numMasked = Utility.NumofNonZeros(maskbin);

			int[] prefix = new int[maskbin.length - numMasked];
			CFLOBDD[] varsUsed = new CFLOBDD[prefix.length];
			int ind = 0;
			for (int i = 0; i < maskbin.length; i++) {
				if (maskbin[i] == 0) {
					prefix[ind] = ipbin[i];
					varsUsed[ind] = vars[i];
					ind++;
				}
			}

			return EncodePrefix(prefix, varsUsed, prefix.length);
		}

	}

	/***
	 * convert a range of protocol numbers to a bdd representation
	 */
	protected CFLOBDD ConvertProtocol(Range r) {
		return ConvertRange(r, protocol, protocolBits);

	}

	/**
	 * convert a range of source port numbers to a bdd representation
	 */
	protected CFLOBDD ConvertSrcPort(Range r) {
		return ConvertRange(r, srcPort, portBits);
	}

	/**
	 * convert a range of destination port numbers to a bdd representation
	 */
	protected CFLOBDD ConvertDstPort(Range r) {
		return ConvertRange(r, dstPort, portBits);
	}

	/**
	 * 
	 * @param r    - the range
	 * @param vars - bdd variables used
	 * @param bits - number of bits in the representation
	 * @return the corresponding bdd node
	 */
	private CFLOBDD ConvertRange(Range r, CFLOBDD[] vars, int bits) {

		LinkedList<int[]> prefix = Utility.DecomposeInterval(r, bits);
		// System.out.println(vars.length);
		if (prefix.size() == 0) {
			return bddTrue.clone();
		}



		CFLOBDD tempnode = bddTrue.clone();
		for (int i = 0; i < prefix.size(); i++) {
			if (i == 0) {
				tempnode = EncodePrefix(prefix.get(i), vars, bits);
			} else {
				CFLOBDD tempnode2 = EncodePrefix(prefix.get(i), vars, bits);
				CFLOBDD tempnode3 = CFLOBDD.or(tempnode, tempnode2);
				DerefInBatch(new CFLOBDD[] { tempnode, tempnode2 });
				tempnode = tempnode3;
			}
		}
		return tempnode;
	}

	/**
	 * 
	 * @param prefix -
	 * @param vars   - bdd variables used
	 * @param bits   - number of bits in the representation
	 * @return a bdd node representing the predicate e.g. for protocl, bits = 8,
	 *         prefix = {1,0,1,0}, so the predicate is protocol[4] and (not
	 *         protocol[5]) and protocol[6] and (not protocol[7])
	 */
	private CFLOBDD EncodePrefix(int[] prefix, CFLOBDD[] vars, int bits) {
		if (prefix.length == 0) {
			return bddTrue.clone();
		}

		CFLOBDD tempnode = bddTrue.clone();
		for (int i = 0; i < prefix.length; i++) {
			if (i == 0) {
				tempnode = EncodingVar(vars[bits - prefix.length + i], prefix[i]);
			} else {
				CFLOBDD tempnode2 = EncodingVar(vars[bits - prefix.length + i], prefix[i]);
				CFLOBDD tempnode3 = CFLOBDD.and(tempnode, tempnode2);
				// do not need tempnode2, tempnode now
				// aclBDD.deref(tempnode2);
				// aclBDD.deref(tempnode);
				DerefInBatch(new CFLOBDD[] { tempnode, tempnode2 });
				// refresh tempnode 3
				tempnode = tempnode3;
			}
		}
		return tempnode;
	}

	/***
	 * return a bdd node representing the predicate on the protocol field
	 */
	private CFLOBDD EncodeProtocolPrefix(int[] prefix) {
		return EncodePrefix(prefix, protocol, protocolBits);
	}

	/**
	 * print out a graph for the bdd node var
	 */
	public void PrintVar(CFLOBDD var) {
		if (var.isValid()) {
			var.print();
			System.out.println("BDD node " + var + " printed.");
		} else {
			System.err.println(var + " is not a valid BDD node!");
		}
	}

	/**
	 * return the size of the bdd tree
	 */
	public int getNodeSize(CFLOBDD bddnode) {
		//TODO: implement
		System.err.println("getNodeSize is not implemented yet!");
		return 0;
	}

	/*
	 * cleanup the bdd after usage
	 */
	public void CleanUp() {
		CFLOBDD.dispose_module();
	}

	/***
	 * var is a BDD variable if flag == 1, return var if flag == 0, return not var,
	 * the new bdd node is referenced.
	 */
	private CFLOBDD EncodingVar(CFLOBDD var, int flag) {
		if (flag == 0) {
			CFLOBDD tempnode = CFLOBDD.not(var);
			// no need to ref the negation of a variable.
			// the ref count is already set to maximal
			// aclBDD.ref(tempnode);
			return tempnode;
		}
		if (flag == 1) {
			return var.clone();
		}

		// should not reach here
		throw new IllegalArgumentException("flag can only be 0 or 1!");
	}

	// new added
	public CFLOBDD apply_rewrite(CFLOBDD old_pkt, CFLOBDD exists_quant, CFLOBDD new_val) {
		// System.out.println("new exist");
		CFLOBDD tmp1 = CFLOBDD.and(old_pkt, exists_quant);
		CFLOBDD not_exist_quant = CFLOBDD.not(exists_quant);
		CFLOBDD tmp2 = CFLOBDD.and(tmp1, not_exist_quant);
		CFLOBDD masked_val = CFLOBDD.and(tmp2, new_val);
		CFLOBDD res = CFLOBDD.or(tmp2, masked_val);
		not_exist_quant.deref();
		tmp2.deref();
		masked_val.deref();
		tmp1.deref();
		return res;
	}

	/// Takes ownership of bdd2
	public CFLOBDD orto(CFLOBDD bdd1, CFLOBDD bdd2) {
		CFLOBDD res = CFLOBDD.or(bdd1, bdd2);
		bdd1.deref();
		return res;
	}

	public static void main(String[] args) throws IOException {

		/****
		 * it is to test the translation from an interval of port numbers to bdd
		 */
		/*
		 * BDDPacketSet bps = new BDDPacketSet(); int var = bps.ConvertProtocol(new
		 * Range(16,31)); bps.PrintVar(var); bps.CleanUp();
		 */

		/**
		 * test whether translate IP address correctly
		 */

		/*
		 * BDDPacketSet bps = new BDDPacketSet(); int var =
		 * bps.ConvertIPAddress("192.192.200.2", "0.0.255.255", bps.srcIP);
		 * bps.PrintVar(var); bps.CleanUp();
		 */

		/**
		 * test conversion of an inverval
		 */
		/*
		 * BDDACLWrapper bps = new BDDACLWrapper(); Range r = new Range(123,123); int
		 * bddnode = bps.ConvertDstPort(r); bps.PrintVar(bddnode);
		 */

		/**
		 * compare packet set conversion and bdd conversion this is the problem.
		 * actually you cannot convert the following things to a single range.
		 */

		/*
		 * Range r1 = PacketSet.convertIPtoIntegerRange("0.0.0.0", "255.255.255.0");
		 * System.out.println(r1);
		 * 
		 * Range r2 = PacketSet.convertIPtoIntegerRange("0.0.0.255", "255.255.255.0");
		 * System.out.println(r2);
		 */

		/******************
		 * test conversion for one rule
		 */

		/*
		 * NetworkConfig net = ParseTools.LoadNetwork("purdue.ser"); Hashtable<String,
		 * RouterConfig> routers = net.tableOfRouters; RouterConfig aRouter =
		 * routers.get("config822"); Hashtable<String, InterfaceConfig> interfaces =
		 * aRouter.tableOfInterfaceByNames; InterfaceConfig aInterface =
		 * interfaces.get("Vlan1000"); String aclName = aInterface.outFilters.get(0);
		 * System.out.println(aclName);
		 * 
		 * Hashtable<String, LinkedList<ACLRule>> tACLs = aRouter.tableOfACLs;
		 * LinkedList<ACLRule> acl = tACLs.get(aclName); acl.get(0).permitDeny = "deny";
		 * acl.get(3).permitDeny = "deny"; acl.get(8).permitDeny = "deny"; for(int i =
		 * 0; i < acl.size(); i ++) { System.out.println(acl.get(i)); }
		 * 
		 * BDDACLWrapper bps = new BDDACLWrapper(); int var = bps.ConvertACLs(acl);
		 * bps.PrintVar(var); bps.CleanUp();
		 */

		/***
		 * check the size of a single acl rule
		 */
		BDDACLWrapper bps = new BDDACLWrapper();
		System.out.println(bps.encodeDstIPPrefix(0, 0));

		/*
		 * StoreACL sa = StoreACL.LoadNetwork("purdue-ACLs.ser");
		 * LinkedList<LinkedList<ACLRule>> acllists = sa.ACLList;
		 * 
		 * 
		 * for(int i = 0; i < acllists.size(); i ++) { LinkedList<ACLRule> acls =
		 * acllists.get(i); for(int j = 0; j < acls.size(); j ++) { ACLRule aclr =
		 * acls.get(j); int aclrnode = bps.ConvertACLRule(aclr);
		 * System.out.println(bps.getNodeSize(aclrnode)); } }
		 */

		/**
		 * test group function
		 */
		/*
		 * ACLRule acl0 = new ACLRule(); acl0.permitDeny = "deny"; ACLRule acl1 = new
		 * ACLRule(); acl1.permitDeny = "deny"; ACLRule acl2 = new ACLRule();
		 * acl2.permitDeny = "deny"; ACLRule acl3 = new ACLRule(); acl3.permitDeny =
		 * "deny"; ACLRule acl4 = new ACLRule(); acl4.permitDeny = "deny";
		 * 
		 * LinkedList<ACLRule> acls = new LinkedList<ACLRule>(); acls.add(acl0);
		 * acls.add(acl1); acls.add(acl2); acls.add(acl3); acls.add(acl4);
		 * 
		 * LinkedList<int[]> grouped = BDDPacketSet.GroupACLRules(acls);
		 * 
		 * for(int i = 0; i < grouped.size(); i ++) {
		 * System.out.println(grouped.get(i)[0] + " " + grouped.get(i)[1]); }
		 */

		/**
		 * integer division...
		 */
		// System.out.println(3/2);

		/**
		 * test andinbatch and orinbatch
		 */
		/*
		 * BDDPacketSet bps = new BDDPacketSet(); int var1 = bps.OrInBatch(new
		 * int[]{0,1,0}); bps.PrintVar(var1); int var2 = bps.AndInBatch(new
		 * int[]{1,1,1}); bps.PrintVar(var2); bps.CleanUp();
		 */
	}
}

package application.wan.cflobdd.verifier.apkeep.checker;

import java.util.HashSet;

import org.ants.cflobdd.CFLOBDD;

import application.wan.cflobdd.verifier.apkeep.core.Network;
import application.wan.cflobdd.verifier.apkeep.utils.UtilityTools;
import application.wan.cflobdd.verifier.common.PositionTuple;

public class TranverseNode {
    public static Network net;
    public PositionTuple source;
    public PositionTuple curr;
    public HashSet<CFLOBDD> fw_aps;
    public HashSet<CFLOBDD> acl_aps;
    HashSet<String> visited;

    public TranverseNode(PositionTuple source, HashSet<CFLOBDD> fw_aps, HashSet<CFLOBDD> acl_aps) {
        this.source = source;
        this.curr = source;
        this.fw_aps = new HashSet<CFLOBDD>(fw_aps);
        this.acl_aps = new HashSet<CFLOBDD>(acl_aps);
        visited = new HashSet<String>();
        if (curr.getDeviceName().split(UtilityTools.split_str).length == 1) {
            visited.add(curr.getDeviceName());
        }
    }

    public TranverseNode(PositionTuple source, PositionTuple curr, HashSet<CFLOBDD> fw_aps, HashSet<CFLOBDD> acl_aps,
            HashSet<String> visited) {
        this.source = source;
        this.curr = curr;
        this.fw_aps = new HashSet<CFLOBDD>(fw_aps);
        this.acl_aps = new HashSet<CFLOBDD>(acl_aps);
        this.visited = new HashSet<String>(visited);
        if (curr.getDeviceName().split(UtilityTools.split_str).length == 1) {
            this.visited.add(curr.getDeviceName());
        }
    }
}
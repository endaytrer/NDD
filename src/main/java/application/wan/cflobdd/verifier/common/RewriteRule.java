package application.wan.cflobdd.verifier.common;

import org.ants.cflobdd.CFLOBDD;

public class RewriteRule {

    public String name;

    public CFLOBDD field_bdd;
    public CFLOBDD new_val_bdd;
    public CFLOBDD old_pkt_bdd;

    // public String new_dst_ip;
    public int priority;

    public RewriteRule(long old_src_prefix, int old_src_len, long old_dst_prefix, int old_dst_len, long new_src_prefix,
            int new_src_len, long new_dst_prefix, int new_dst_len, String rname, int p, BDDACLWrapper baw) {
        CFLOBDD old_src;
        if (old_src_len == 0) {
            old_src = BDDACLWrapper.bddTrue.clone();
        } else {
            old_src = baw.encodeSrcIPPrefix(old_src_prefix, old_src_len);
        }
        CFLOBDD old_dst;
        if (old_dst_len == 0) {
            old_dst = BDDACLWrapper.bddTrue.clone();
        } else {
            old_dst = baw.encodeDstIPPrefix(old_dst_prefix, old_dst_len);
        }
        old_pkt_bdd = CFLOBDD.and(old_src, old_dst);
        old_src.deref();
        old_dst.deref();

        CFLOBDD new_src;
        if (new_src_len == 0) {
            new_src = BDDACLWrapper.bddTrue.clone();
        } else {
            new_src = baw.encodeSrcIPPrefix(new_src_prefix, new_src_len);
        }
        CFLOBDD new_dst;
        if (new_dst_len == 0) {
            new_dst = BDDACLWrapper.bddTrue.clone();
        } else {
            new_dst = baw.encodeDstIPPrefix(new_dst_prefix, new_dst_len);
        }
        new_val_bdd = CFLOBDD.and(new_src, new_dst);
        new_src.deref();
        new_dst.deref();

        field_bdd = baw.IPField;
        name = rname;
        priority = p;
    }

    public RewriteRule(CFLOBDD old_val, CFLOBDD field, CFLOBDD new_val, String rname, int p) {
        old_pkt_bdd = old_val;
        field_bdd = field;
        new_val_bdd = new_val;
        name = rname;
        priority = p;
    }

    @Override
    public boolean equals(Object o) {
        RewriteRule rule = (RewriteRule) o;
        if (!name.equals(rule.name))
            return false;
        if (priority != rule.priority)
            return false;
        return true;
    }
    // public void setDstIP(String prefix)
    // {
    // new_dst_ip = prefix;
    // }

    public void setName(String rname) {
        // TODO Auto-generated method stub
        name = rname;
    }

    public String toString() {
        return old_pkt_bdd + ", " + new_val_bdd;
    }
}
